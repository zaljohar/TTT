import ZF.StabRigid
import ZF.StabSim

/-!
The encoding subset of a single orbit. Its stabilizer is exactly H.
The tests are individually determined by the orbit point. We keep the
same witness in H for all tests in a tuple, including in nonstandard
models with externally infinite tuples.
-/
namespace ZF.Stab
open Stage Ray Tower Orbit
variable {M : Type} (s : Str M)

def Hits (E Q a j : M) :=
  ∀ w q, Graph s Q w q → ∃ p u, Graph s a q p ∧ Graph s j w u ∧ Edge s E p u

def Encoded (G E X B H Q x Z : M) :=
  ∀ z, s.mem z Z ↔ s.mem z X ∧
    ∃ a j, s.mem a G ∧ s.mem j H ∧ act s B a x z ∧ Hits s E Q a j

def Exact (G X B Y C H : M) :=
  ∃ x Z, s.mem x X ∧ s.mem Z Y ∧ (∀ z, s.mem z Z → ∃ a, s.mem a G ∧ act s B a x z) ∧
    ∀ g, s.mem g G → (s.mem g H ↔ act s C g Z Z)

variable {s} {W E G A H X B F T Q U x y z Z g a p q : M}

lemma positive (h : Models s) (ag : Automorphisms s W E G A) (sg : Subgroup s G H)
    (ih : Inherited s G W A X B) (hx : s.mem x X) (enc : Encoded s G E X B H Q x Z)
    (gh : s.mem g H) (zy : act s B g z y) (yy : s.mem y X) (zz : s.mem z Z) : s.mem y Z := by
  obtain ⟨zx,b,j,bg,jh,bx,hits⟩ := (enc _).mp zz
  have gg := sg.1 _ gh
  obtain ⟨c,cg,mc⟩ := mul h ag bg gg
  obtain ⟨k,kg,mk⟩ := mul h ag (sg.1 _ jh) gg
  refine (enc _).mpr ⟨yy,c,k,cg,sg.2.2 _ _ _ jh gh kg mk,
    ih.2.2 _ _ _ bg gg cg (mc.act ag cg) _ _ _ hx zx yy bx zy,?_⟩
  intro w q wq
  obtain ⟨p,u,qp,wu,ed⟩ := hits _ _ wq
  have au := (ag.1 _).mp gg
  obtain ⟨v,pv⟩ := au.2.1 _ (((ag.1 _).mp bg).entry h qp).2.1
  obtain ⟨r,ur⟩ := au.2.1 _ (((ag.1 _).mp (sg.1 _ jh)).entry h wu).2.1
  exact ⟨v,r,mc _ _ _ qp pv,mk _ _ _ wu ur,(au.2.2.2 _ _ _ _ pv ur).2.mp ed⟩

lemma carries (h : Models s) (ag : Automorphisms s W E G A) (sg : Subgroup s G H)
    (ih : Inherited s G W A X B) (hx : s.mem x X) (enc : Encoded s G E X B H Q x Z)
    (gh : s.mem g H) : Carries s X B g Z Z := by
  have gg := sg.1 _ gh
  obtain ⟨i,ig,iv⟩ := inv h ag gg
  have ii := ih.2.1 _ _ gg ig (iv.act ag gg ig)
  intro z y zz yy zy
  exact ⟨positive h ag sg ih hx enc gh zy yy,
    positive h ag sg ih hx enc (sg.2.1 _ _ gh ig iv) ((ii _ _ zz yy).mp zy) zz⟩

lemma determined {b r : M} (h : Models s) (ag : Automorphisms s W E G A)
    (ih : Inherited s G W A X B) (hx : s.mem x X) (hz : s.mem z X)
    (lock : ∀ k, s.mem k G → act s B k x x → Fixes s k T)
    (ag' : s.mem a G) (bg : s.mem b G) (ax : act s B a x z) (bx : act s B b x z)
    (qt : s.mem q T) (aq : Graph s a q p) (bq : Graph s b q r) : p = r := by
  obtain ⟨i,ig,iv⟩ := inv h ag bg
  obtain ⟨k,kg,m⟩ := mul h ag ag' ig
  have xx := ih.2.2 _ _ _ ag' ig kg (m.act ag kg) _ _ _ hx hz hx ax
    ((ih.2.1 _ _ bg ig (iv.act ag bg ig) _ _ hx hz).mp bx)
  obtain ⟨u,pu⟩ := ((ag.1 _).mp ig).2.1 _ (((ag.1 _).mp ag').entry h aq).2.1
  have uq := (((ag.1 _).mp kg).2.2.2 _ _ _ _ (m _ _ _ aq pu) (lock _ kg xx _ qt)).1.mp rfl
  subst u
  exact (((ag.1 _).mp bg).2.2.2 _ _ _ _ ((iv _ _).mpr pu) bq).1.mp rfl

lemma reverse_inclusion (h : Models s) (ag : Automorphisms s W E G A)
    (sg : Subgroup s G H) (ih : Inherited s G W A X B)
    (ff : Tower.Fin s W F) (su : Sup s G H F) (st : Stable s H F)
    (tp : Tuple s W E U F F Q T) (sim : Simultaneous s G W E F Q)
    (hx : s.mem x X) (lock : ∀ k, s.mem k G → act s B k x x → Fixes s k T)
    (enc : Encoded s G E X B H Q x Z)
    (gg : s.mem g G) (car : Carries s X B g Z Z) : s.mem g H := by
  obtain ⟨i,ig,iv⟩ := inv h ag gg
  obtain ⟨P,fp,ip⟩ := finImage h ((ag.permutations h).1 _ ig) ff
  obtain ⟨D,fd,fd',pd⟩ := finUnion h ff fp
  obtain ⟨a,aa,test⟩ := sim D fd fd'
  obtain ⟨j,jg,jw⟩ := identity h ag
  have jh := su j jg (fun _ e => jw _ (ff.1 _ e))
  obtain ⟨y,yy,ay⟩ := (ih.1 _ aa).1 _ hx
  have yz : s.mem y Z := by
    refine (enc y).mpr ⟨yy,a,j,aa,jh,ay,?_⟩
    intro w q wq
    obtain ⟨p,qp,_,ed⟩ := test _ _ wq
    have wf := (tp.2.2.2.2.2.1 w q wq).1
    exact ⟨p,w,qp,jw _ (ff.1 _ wf),(ed _ (fd' _ wf)).mpr rfl⟩
  obtain ⟨z,zz,gz⟩ := (ih.1 _ gg).1 _ yy
  obtain ⟨_,b,k,bg,kh,bz,hits⟩ := (enc z).mp ((car _ _ yy zz gz).mp yz)
  obtain ⟨c,cg,m⟩ := mul h ag aa gg
  have cz := ih.2.2 _ _ _ aa gg cg (m.act ag cg) _ _ _ hx yy zz ay gz
  apply agree h ag sg su kh gg
  intro w wf
  obtain ⟨q,wq⟩ := tp.2.2.2.2.1 _ wf
  obtain ⟨p,qp,_,ed⟩ := test _ _ wq
  obtain ⟨r,u,qr,wu,ru⟩ := hits _ _ wq
  have uf := st _ _ _ kh wf wu
  have au := (ag.1 _).mp gg
  obtain ⟨v,pv⟩ := au.2.1 _ (((ag.1 _).mp aa).entry h qp).2.1
  have vr := determined h ag ih hx zz lock cg bg cz bz
    (tp.2.2.2.2.2.1 _ _ wq).2.1 (m _ _ _ qp pv) qr
  subst v
  obtain ⟨t,tu⟩ := au.2.2.1 _ (ff.1 _ uf)
  have td := pd _ (ip _ _ uf (au.entry h tu).1 ((ag.2 _ _ _).mpr ⟨ig,(iv _ _).mp tu⟩))
  obtain rfl := (ed _ td).mp ((au.2.2.2 _ _ _ _ pv tu).2.mpr ru)
  exact ⟨u,wu,tu⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

theorem exact_orbit {N L C R J n V S Y D : M} (h : Models s)
    (b : Built s N L C R J W E) (ag : Automorphisms s W E G A)
    (ss : Supports s G W A S) (ih : Inherited s G W A X B)
    (nx : Next s G S X B Y D) (t : Tail s W U) (wd : Widen s W n U V)
    (hc : HasCodes s G W A U X B) (sg : Subgroup s G H)
    (ff : Tower.Fin s W F) (fv : Tower.Sub s F V) (su : Sup s G H F) :
    Exact s G X B Y D H := by
  obtain ⟨K,fk,kf,sk,stable,_⟩ := least h b ag sg ff su
  have kv : Tower.Sub s K V := fun _ e => fv _ (kf _ e)
  obtain ⟨Q,T,tp⟩ := tuple h b t wd fk fk kv (fun _ e => e)
  have sim := simultaneous h b ag t wd fk kv tp
  obtain ⟨x,hx,lock⟩ := lock_tests h b ag t hc tp.1 tp.2.1 tp.2.2.1
  obtain ⟨Z,enc⟩ : ∃ Z, Encoded s G E X B H Q x Z := by unfold Encoded; separate_fo h
  obtain ⟨I,ii⟩ := stabilizer h G A K
  have zy : s.mem Z Y := by
    refine (nx.1 _).mpr ⟨fun _ e => ((enc _).mp e).1,I,(ss _).mpr ⟨K,fk,ii⟩,?_⟩
    intro g gg gi
    apply carries h ag sg ih hx enc
    exact sk _ gg (fun _ ke => ((ag.2 _ _ _).mp (((ii _).mp gi).2 _ ke)).2)
  refine ⟨x,Z,hx,zy,?_,?_⟩
  · intro z zz
    obtain ⟨_,a,_,aa,_,az,_⟩ := (enc _).mp zz
    exact ⟨a,aa,az⟩
  · intro g gg
    rw [transfer h nx.2 gg zy zy]
    exact ⟨carries h ag sg ih hx enc,
      reverse_inclusion h ag sg ih fk sk stable tp sim hx lock enc gg⟩

end ZF.Stab
