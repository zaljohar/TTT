import ZF.RadiusLocal

/-! Moving finite partial diagrams across a graph isomorphism.
Only the inner ball must reflect equality of colours. -/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)

def Diagram (E p : M) := ∀ x y u v, Graph s p x y → Graph s p u v →
  (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v)

def Like (x y : M) := ∀ c, Col s x c ↔ Col s y c

def Reflect (U p : M) := ∀ x y z w, s.mem x U → s.mem z U →
  Graph s p x y → Graph s p z w → Like s y w → Like s x z

def Square (p F g j : M) := ∀ x, s.mem x F →
  ∃ y z w, Graph s p x y ∧ Graph s g x z ∧ Graph s p z w ∧ Graph s j y w

def Pulled (p j x z : M) := ∃ y w, Graph s p x y ∧ Graph s j y w ∧ Graph s p z w

variable {s} {N L C D J W E G A X Y U V F T g j p q f : M}

theorem Diagram.eq (d : Diagram s E p) {x y z : M} (a : Graph s p x y)
    (b : Graph s p x z) : y = z := (d _ _ _ _ a b).1.mp rfl

theorem Diagram.inj (d : Diagram s E p) {x y z : M} (a : Graph s p x y)
    (b : Graph s p z y) : x = z := (d _ _ _ _ a b).1.mpr rfl

theorem Diagram.rev (d : Diagram s E p) (pq : Reverse s p q) : Diagram s E q := by
  intro x y u v xy uv
  obtain ⟨e,i⟩ := d _ _ _ _ ((pq.2 _ _).mp xy) ((pq.2 _ _).mp uv)
  exact ⟨e.symm,i.symm⟩

theorem Diagram.pull (d : Diagram s E p) (a : Auto s W E j)
    {x z u v : M} (xz : Pulled s p j x z) (uv : Pulled s p j u v) :
    (x = u ↔ z = v) ∧ (Edge s E x u ↔ Edge s E z v) := by
  obtain ⟨y,w,xy,yw,zw⟩ := xz
  obtain ⟨t,k,ut,tk,vk⟩ := uv
  obtain ⟨e,i⟩ := d _ _ _ _ xy ut
  obtain ⟨e',i'⟩ := a.2.2.2 _ _ _ _ yw tk
  obtain ⟨e'',i''⟩ := d _ _ _ _ zw vk
  exact ⟨e.trans (e'.trans e''.symm),i.trans (i'.trans i''.symm)⟩

theorem finMap (h : Models s) (ff : Tower.Fin s W F) (f : M)
    (un : ∀ x y z, Graph s f x y → Graph s f x z → y=z) :
    ∃ T, Tower.Fin s W T ∧ ∀ x y, s.mem x F → s.mem y W → Graph s f x y → s.mem y T := by
  obtain ⟨P,hP⟩ := h.power W
  obtain ⟨R,hR⟩ : ∃ R, ∀ a, s.mem a R ↔ s.mem a P ∧
      ∃ Q, Tower.Fin s W Q ∧ ∀ x y, s.mem x a → s.mem y W → Graph s f x y → s.mem y Q := by
    separate_fo h
  suffices s.mem F R from ((hR _).mp this).2
  apply ff.2 R
  · exact (hR _).mpr ⟨(hP _).mpr (Tower.fin0 h W).1,s.zero,Tower.fin0 h W,
      fun x _ hx => (h.empty _ hx).elim⟩
  intro a x b ha hx hb
  obtain ⟨aw,Q,fq,bq⟩ := (hR _).mp ha
  refine (hR _).mpr ⟨(hP _).mpr ?_,?_⟩
  · intro z hz
    rcases (hb _).mp hz with e|rfl
    · exact (hP _).mp aw _ e
    · exact hx
  by_cases ex : ∃ y, s.mem y W ∧ Graph s f x y
  · obtain ⟨y,hy,xy⟩ := ex
    obtain ⟨K,hK⟩ := h.adjoin Q y
    refine ⟨K,Tower.finIns fq hy hK,?_⟩
    intro u v hu hv uv
    apply (hK _).mpr
    exact ((hb _).mp hu).imp (fun au => bq _ _ au hv uv) (fun e => un _ _ _ (e ▸ uv) xy)
  · refine ⟨Q,fq,?_⟩
    intro u v hu hv uv
    exact bq _ _ (((hb _).mp hu).resolve_right (fun e => ex ⟨v,hv,e ▸ uv⟩)) hv uv

theorem extendDiagram (h : Models s) (ext : FinExtend s W E G)
    (d : Diagram s E f) (ff : Tower.Fin s W F) (ft : Tower.Fin s W T)
    (ent : ∀ t, s.mem t f → ∃ x y, t=s.pair x y ∧ (s.mem x F ∨ s.mem x T) ∧
      s.mem y W ∧ Like s x y) : ∃ k, s.mem k G ∧ Sub s f k := by
  obtain ⟨P,hP,fp,tp⟩ := Tower.finUnion h ff ft
  obtain ⟨Q,hQ,pq⟩ := finMap h hP f (fun _ _ _ => d.eq)
  obtain ⟨R,hR,pr,qr⟩ := Tower.finUnion h hP hQ
  apply ext
  refine ⟨?_,d,R,hR,?_⟩
  · intro t ht
    obtain ⟨x,y,rfl,hx,hy,xy⟩ := ent _ ht
    exact ⟨x,y,rfl,hP.1 _ (hx.elim (fp _) (tp _)),hy,xy⟩
  · intro x y xy
    obtain ⟨u,v,e,hu,hv,_⟩ := ent _ xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    have hp := hu.elim (fp _) (tp _)
    exact ⟨pr _ hp,qr _ (pq _ _ hp hv xy)⟩

theorem pullExtension (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (d : Diagram s E p)
    (bij : Tower.Bij s U V p) (ref : Reflect s U p) (tx : Tail s W U)
    (ty : Tail s W V)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T) (st : Tower.Sub s T U)
    (hg : s.mem g G) (hj : s.mem j G) (sq : Square s p F g j) :
    ∃ k, s.mem k G ∧ (∀ a b, s.mem a F → Graph s g a b → Graph s k a b) ∧ Square s p T k j := by
  have ga := (ag.1 _).mp hg
  have ja := (ag.1 _).mp hj
  obtain ⟨P,hP⟩ := TreeRec.pairBox h W W
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t P ∧
      ∃ x z, t = s.pair x z ∧
        ((s.mem x F ∧ Graph s g x z) ∨ (s.mem x T ∧ s.mem z U ∧ Pulled s p j x z)) := by
    separate_fo h
  have aux {x z} (xz : Graph s f x z) : Pulled s p j x z := by
    obtain ⟨_,u,v,e,uv⟩ := (hf _).mp xz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    rcases uv with ⟨xf,gx⟩|⟨_,_,a⟩
    · obtain ⟨y,t,w,xy,gt,tw,yw⟩ := sq _ xf
      obtain rfl := (ga.2.2.2 _ _ _ _ gx gt).1.mp rfl
      exact ⟨y,w,xy,yw,tw⟩
    · exact a
  have df : Diagram s E f := fun _ _ _ _ a c => d.pull ja (aux a) (aux c)
  have ent : ∀ t, s.mem t f → ∃ x z, t=s.pair x z ∧ (s.mem x F ∨ s.mem x T) ∧
        s.mem z W ∧ Like s x z := by
    intro t ht
    obtain ⟨_,x,z,rfl,xz⟩ := (hf _).mp ht
    rcases xz with ⟨xf,gx⟩|⟨xt,zu,y,w,xy,yw,zw⟩
    · exact ⟨x,z,rfl,.inl xf,(ga.entry h gx).2⟩
    · exact ⟨x,z,rfl,.inr xt,tx.1 _ zu,ref _ _ _ _ (st _ xt) zu xy zw (ja.entry h yw).2.2⟩
  obtain ⟨k,hk,fk⟩ := extendDiagram h (finiteExtension h b ag) df ff ft ent
  refine ⟨k,hk,?_,?_⟩
  · intro a c af ac
    exact fk _ ((hf _).mpr ⟨hP _ _ (ff.1 _ af) (ga.entry h ac).2.1,a,c,rfl,.inl ⟨af,ac⟩⟩)
  · intro x xt
    obtain ⟨y,hy,xy⟩ := bij.1 _ (st _ xt)
    obtain ⟨w,yw⟩ := ja.2.1 _ (ty.1 _ hy)
    have hw := (ty.inv h b ag).2 _ _ _ hj hy (ja.entry h yw).2.1 ((ag.2 _ _ _).mpr ⟨hj,yw⟩)
    obtain ⟨z,hz,zw⟩ := bij.2.1 _ hw
    have zu : s.mem z U := by
      exact hz
    exact ⟨y,z,w,xy,fk _ ((hf _).mpr ⟨hP _ _ (ft.1 _ xt) (tx.1 _ hz),x,z,rfl,
      .inr ⟨xt,zu,y,w,xy,yw,zw⟩⟩),zw,yw⟩

end ZF.Ray
