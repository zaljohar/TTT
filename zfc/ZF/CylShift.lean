import ZF.CylFactors
import ZF.CylPull

/-!
# The simultaneous shift in the quotient

If S advances the cut on the label stream, [f] is sent to [f ∘ S].
The past stream makes precomposition surjective. The ultrafilter need
only preserve decisions on local sets, including equality of local
representatives and the individual membership tests.
-/
namespace ZF.Cyl
open Stage Ultra Product Code TreeRec
variable {M : Type} {s : Str M} {N I G U S D T H b X V F Q p B : M}

theorem local_rel (base : Base s G) (fv : Factors s H b I G X V)
    {f g k l : M} (mf : MapInto s I X f) (mg : MapInto s I X g)
    (lf : Local s I G f) (lg : Local s I G g) (h : Models s)
    (nk : (store s b).num k) (nl : (store s b).num l) :
    ∃ J, s.mem J G ∧ ∀ i j, s.mem i I → s.mem j I → Graph s J i j →
      (Rel s V k l f g i ↔ Rel s V k l f g j) := by
  obtain ⟨A,ha,ca⟩ := lf
  obtain ⟨C,hc,cc⟩ := lg
  obtain ⟨D,hd,cd⟩ := fv.2.2 k l nk nl
  obtain ⟨P,hp,pa,pc⟩ := base.2 _ _ ha hc
  obtain ⟨J,hj,jp,jd⟩ := base.2 _ _ hp hd
  refine ⟨J,hj,?_⟩
  intro i j hi hj' ij
  have ff := fun x => ca _ _ x hi hj' (pa _ (jp _ ij))
  have gg := fun x => cc _ _ x hi hj' (pc _ (jp _ ij))
  constructor
  · rintro ⟨E,x,y,ie,fx,gy,ed⟩
    obtain ⟨R,jr⟩ := fv.1.1 j hj'
    exact ⟨R,x,y,jr,(ff x).mp fx,(gg y).mp gy,
      (cd _ _ _ _ _ _ hi hj' (jd _ ij) ie jr (mf.entry h fx).2 (mg.entry h gy).2).mp ed⟩
  · rintro ⟨R,x,y,jr,fx,gy,ed⟩
    obtain ⟨E,ie⟩ := fv.1.1 i hi
    exact ⟨E,x,y,ie,(ff x).mpr fx,(gg y).mpr gy,
      (cd _ _ _ _ _ _ hi hj' (jd _ ij) ie jr (mf.entry h fx).2 (mg.entry h gy).2).mpr ed⟩

theorem pull_edge (h : Models s) (sys : System s N I G U S D T)
    (fv : Factors s H b I G X V) (tail : Tails s b I X V S) (sp : LocalSpace s I G X F)
    {f g u v k l : M} (hf : s.mem f F) (hg : s.mem g F)
    (fu : Pulled s I S f u) (gv : Pulled s I S g v)
    (nk : (store s b).num k) (nl : (store s b).num l) :
    Large s U (Rel s V k l f g) ↔ Large s U (Rel s V (su s k) (su s l) u v) := by
  obtain ⟨mf,lf⟩ := (sp _).mp hf
  obtain ⟨mg,lg⟩ := (sp _).mp hg
  refine transport h sys (by separate_fo h) (local_rel sys.1 fv mf mg lf lg h nk nl) ?_
  intro i j hi ij
  have hj := (sys.2.2.1.1.entry h ij).2
  constructor
  · rintro ⟨A,x,y,ia,ux,vy,ed⟩
    obtain ⟨R,jr⟩ := fv.1.1 j hj
    have fx := (fu _ _ x hi ij).mp ux
    have gy := (gv _ _ y hi ij).mp vy
    exact ⟨R,x,y,jr,fx,gy,(tail _ _ _ _ _ _ _ _ hi ij ia jr nk nl
      (mf.entry h fx).2 (mg.entry h gy).2).mp ed⟩
  · rintro ⟨R,x,y,jr,fx,gy,ed⟩
    obtain ⟨A,ia⟩ := fv.1.1 i hi
    exact ⟨A,x,y,ia,(fu _ _ x hi ij).mpr fx,(gv _ _ y hi ij).mpr gy,
      (tail _ _ _ _ _ _ _ _ hi ij ia jr nk nl (mf.entry h fx).2 (mg.entry h gy).2).mpr ed⟩

theorem permutation (h : Models s) (sy : Syntax s (store s b) H)
    (sys : System s N I G U S D T) (fv : Factors s H b I G X V) (tail : Tails s b I X V S)
    (sp : LocalSpace s I G X F) (atq : Atomic s I U F Q p) (rd : Read s b U V p B) :
    ∃ r, Iter.Permutation s Q r ∧ Iter.ShiftLaw s b Q B r := by
  obtain ⟨A,ha⟩ := pairBox h Q Q
  obtain ⟨r,hr⟩ : ∃ r, ∀ z, s.mem z r ↔ s.mem z A ∧
    ∃ x y f g, z = s.pair x y ∧ Graph s p f x ∧ Graph s p g y ∧ Pulled s I S f g := by
    separate_fo h
  have pp := atq.2.1.atPair h
  have gr (x y) : Iter.graph s r x y ↔
      ∃ f g, Graph s p f x ∧ Graph s p g y ∧ Pulled s I S f g := by
    refine (hr _).trans ⟨?_,?_⟩
    · rintro ⟨_,a,d,f,g,eq,rest⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact ⟨f,g,rest⟩
    · rintro ⟨f,g,fx,gy,fg⟩
      exact ⟨ha _ _ ((pp _ _).mp fx).1 ((pp _ _).mp gy).1,x,y,f,g,rfl,fx,gy,fg⟩
  have inj {x y z w} (xy : Iter.graph s r x y) (zw : Iter.graph s r z w) :
      x = z ↔ y = w := by
    obtain ⟨f,g,fx,gy,fg⟩ := (gr _ _).mp xy
    obtain ⟨u,v,uz,vw,uv⟩ := (gr _ _).mp zw
    exact (equal_quot h sys.2.1.1 atq fx uz).trans
      ((pull_equal h sys sp ((pp _ _).mp fx).2.1 ((pp _ _).mp uz).2.1 fg uv).trans
        (equal_quot h sys.2.1.1 atq gy vw).symm)
  refine ⟨r,⟨?_,?_,fun _ _ _ _ _ _ a b => (inj a b).mp rfl,
    fun _ _ _ _ _ _ a b => (inj a b).mpr rfl⟩,?_⟩
  · intro x hx
    obtain ⟨f,fx⟩ := atq.2.2.2.1 _ hx
    obtain ⟨g,hg,fg⟩ := pull h sys.2.2.1 sp ((pp _ _).mp fx).2.1
    obtain ⟨y,gy,_⟩ := atq.2.2.1 _ hg
    exact ⟨y,((pp _ _).mp gy).1,(gr _ _).mpr ⟨f,g,fx,gy,fg⟩⟩
  · intro y hy
    obtain ⟨g,gy⟩ := atq.2.2.2.1 _ hy
    obtain ⟨f,hf,fg⟩ := undo h sys sp ((pp _ _).mp gy).2.1
    obtain ⟨x,fx,_⟩ := atq.2.2.1 _ hf
    exact ⟨x,((pp _ _).mp fx).1,(gr _ _).mpr ⟨f,g,fx,gy,fg⟩⟩
  · intro k l x y z w nk nl _ _ _ _ xz yw
    obtain ⟨f,u,fx,uz,fu⟩ := (gr _ _).mp xz
    obtain ⟨g,v,gy,vw,gv⟩ := (gr _ _).mp yw
    exact (rd _ _ _ _ _ _ (Shift.ns sy nk) (Shift.ns sy nl) uz vw).trans
      ((pull_edge h sys fv tail sp ((pp _ _).mp fx).2.1 ((pp _ _).mp gy).2.1 fu gv nk nl).symm.trans
        (rd _ _ _ _ _ _ nk nl fx gy).symm)

theorem typed_shift (h : Models s) (streams : Streams s) (los : TransferLaw s)
    (e : Tangled s) : LinkWitnesses s := by
  obtain ⟨H,b,X,E,good,can,ne,all⟩ := e
  obtain ⟨sy,ni,_⟩ := canonicalFacts h good can
  obtain ⟨Z,iz⟩ := Ranks.iso h sy ni
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨I,G,U,S,D,T,sys⟩ := streams N hn
  obtain ⟨V,fv,tail⟩ := factors h hn iz sy sys all
  obtain ⟨F,sp⟩ := local_space h I G X
  have lc := local_choice h ne sp
  have fam : Family s I F := fun _ hf => ((sp _).mp hf).1.1
  obtain ⟨Q,p,atq⟩ := atomic_transfer h I U F sys.2.1 fam
  obtain ⟨B,rd⟩ := quotient_links h sy sys.2.1.1 fam atq V
  obtain ⟨r,pr,law⟩ := permutation h sy sys fv tail sp atq rd
  have req := los H b I G U X V F Q p B good can sys.1 sys.2.1 ne fv sp lc atq rd
  obtain ⟨a,L,T',rest⟩ := (typed_requirement_iff h good sy).mp req
  obtain ⟨f,hf⟩ := local_inh h sys.1 lc
  obtain ⟨x,fx,_⟩ := atq.2.2.1 f hf
  exact ⟨H,b,Q,B,r,a,L,T',good,can,⟨x,((atq.2.1.atPair h _ _).mp fx).1⟩,pr,law,rest⟩
end ZF.Cyl
