import ZF.RestoreEdges

/-! Internal suffixes of finite chains. Labels use ordinary finite ordinals
until the final indexing of the stored relation on syntax codes. -/
namespace ZF.Restore
open Stage Tower Orbit Code
variable {M : Type} (s : Str M)

def Label (f r i a : M) := Num s a ∧ ∃ k l, Graph s f i k ∧ Graph s f a l ∧ Iter.graph s r k l
def Head (f r i a : M) := ∃ j x y, Succ s i j ∧ Label s f r i x ∧
    Label s f r j y ∧ Lower s x y a

def Link (W E r k X p Y q : M) :=
  ∀ l m x y a d, Iter.graph s r k l → Iter.graph s r (su s k) m →
    s.mem x W → s.mem y W → s.mem a X → s.mem d Y →
    Graph s p x a → Graph s q y d → (Iter.edge s E l m x y ↔ s.mem a d)

def Tail (f n W E r G S D i : M) :=
  Determined s D ∧
  ∀ j k, s.mem j n → Up s j i → Graph s f j k →
    ∃ X A p Y B q, Entry s D k X A p ∧ Entry s D (su s k) Y B q ∧
    Action s G S X A ∧ Fixed s G S X A ∧ Tower.Next s G S X A Y B ∧
    Bij s W X p ∧ Bij s W Y q ∧ Link s W E r k X p Y q

def Ready (f n W E r G S L i : M) :=
  ∀ a k, Head s f r i a → Graph s f i k →
    ∃ X A p, Node s L a X A p ∧
      ∀ U C j, Action s G S U C → Fixed s G S U C → Isomorphism s G U C X A j →
        ∃ D u, Entry s D k U C u ∧ Bij s W U u ∧ Align s W U X p j u ∧
          Tail s f n W E r G S D i

variable {s} {b f n W E r G S L D i j k a d X A p Y B q : M}

lemma label (iso : Ranks.Iso s b f) (sr : Selection s b r) (ni : Num s i) :
    ∃ a, Label s f r i a := by
  obtain ⟨k,hk⟩ := iso.1.2.1 _ ni
  have ik := (hk k).mpr rfl
  obtain ⟨l,nl,kl⟩ := sr.2.1 _ (iso.2.1 _ _ ni ik)
  obtain ⟨a,na,al⟩ := iso.2.2.1 _ nl
  exact ⟨a,na,k,l,ik,al,kl⟩

lemma strict (iso : Ranks.Iso s b f) (sr : Selection s b r) (ni : Num s i)
    (nj : Num s j) (ij : s.mem i j) (hi : Label s f r i a) (hj : Label s f r j d) :
    s.mem a d := by
  obtain ⟨na,_,_,ik,al,kl⟩ := hi
  obtain ⟨nd,_,_,jk,dl,jl⟩ := hj
  exact (iso.2.2.2 _ _ _ _ na nd al dl).2.mpr
    (sr.2.2.2 _ _ _ _ kl jl ((iso.2.2.2 _ _ _ _ ni nj ik jk).2.mp ij))

lemma head (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r) (ni : Num s i) :
    ∃ a, Head s f r i a := by
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  obtain ⟨x,hx⟩ := label iso sr ni
  obtain ⟨y,hy⟩ := label iso sr nj
  obtain ⟨a,lo⟩ := lowerExists h hy.1 (strict iso sr ni nj (succMem sj) hx hy)
  exact ⟨a,j,x,y,sj,hx,hy,lo⟩

lemma headNum (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r)
    (ni : Num s i) (ha : Head s f r i a) : Num s a := by
  obtain ⟨_,_,_,sj,hx,hy,lo⟩ := ha
  exact (usable h hy.1 (strict iso sr ni (succNum h ni sj) (succMem sj) hx hy) lo).1

lemma nextEdge (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r)
    (ed : Edges s f W G S L E) (ni : Num s i) (sj : Succ s i j)
    (ha : Head s f r i a) (ik : Graph s f i k) :
    ∃ d t, Head s f r j d ∧ Interval s W G S L a d t ∧
      ∀ l m x y, Iter.graph s r k l → Iter.graph s r (su s k) m →
        s.mem x W → s.mem y W → (Iter.edge s E l m x y ↔ Graph s t x y) := by
  obtain ⟨j',c,d,sj',hc,hd,lo⟩ := ha
  obtain rfl := succEq h sj sj'
  have nj := succNum h ni sj
  have cd := strict iso sr ni nj (succMem sj) hc hd
  have dz : d ≠ s.zero := fun e => h.empty _ (e ▸ cd)
  obtain ⟨w,sw⟩ := h.adjoin j j
  obtain ⟨z,hz⟩ := label iso sr (succNum h nj sw)
  have headD : Head s f r j d := ⟨w,d,z,sw,hd,hz,.inl ⟨dz,rfl⟩⟩
  obtain ⟨nc,k',l,ik',cl,kl⟩ := hc
  obtain ⟨nd,u,m,ju,dm,um⟩ := hd
  obtain rfl := (iso.2.2.2 _ _ _ _ ni ni ik ik').1.mp rfl
  have eq : u = su s k := (iso.1.2.2.2 _ _ _ _ ni sj ik).mp ju
  subst u
  obtain ⟨t,it,ln⟩ := ed _ _ _ _ _ nc nd cd lo cl dm
  refine ⟨d,t,headD,it,?_⟩
  intro l' m' x y kl' um' hx hy
  obtain rfl := sr.2.2.1 _ _ _ kl kl'
  obtain rfl := sr.2.2.1 _ _ _ um um'
  exact ln _ _ hx hy

lemma insert (h : Models s) (dk : Determined s D) (k X A p : M) :
    ∃ R, Determined s R ∧ Entry s R k X A p ∧
      ∀ l Y B q, l ≠ k → Entry s D l Y B q → Entry s R l Y B q := by
  obtain ⟨R,set,keep⟩ := overwrite h D k (s.pair X (s.pair A p))
  refine ⟨R,?_,(set _).mpr rfl,fun _ _ _ _ ne e => (keep _ ne _).mpr e⟩
  intro l U C u V F v e d
  by_cases lk : l = k
  · subst l
    obtain ⟨rfl,eq⟩ := h.pair_inj.mp (((set _).mp e).trans ((set _).mp d).symm)
    exact ⟨rfl,h.pair_inj.mp eq⟩
  · exact dk _ _ _ _ _ _ _ ((keep _ lk _).mp e) ((keep _ lk _).mp d)

lemma emptyDet (h : Models s) : Determined s s.zero :=
  fun _ _ _ _ _ _ _ e => (h.empty _ e).elim

lemma last (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r)
    (net : Network s W G S L) (nn : Num s n) :
    Ready s f n W E r G S L n := by
  intro a k ha _
  obtain ⟨X,A,p,node⟩ := net.2.1 a (headNum h iso sr nn ha)
  refine ⟨X,A,p,node,?_⟩
  intro U C j _ _ js
  obtain ⟨u,bu,au⟩ := align h (net.2.2.1 _ _ _ _ node).2.2 js.2.1
  obtain ⟨D,det,ek,_⟩ := insert h (emptyDet h) k U C u
  refine ⟨D,u,ek,bu,au,det,?_⟩
  intro i _ hin le
  exact (h.mem_irrefl _ (strip (numGood h (Ray.numLt h nn hin)).1 le hin)).elim

lemma prepend (h : Models s) (iso : Ranks.Iso s b f) (nn : Num s n) (ni : Num s i)
    (sj : Succ s i j) (ik : Graph s f i k)
    (ac : Action s G S X A) (fx : Fixed s G S X A) (nx : Tower.Next s G S X A Y B)
    (bp : Bij s W X p) (bq : Bij s W Y q) (ln : Link s W E r k X p Y q)
    (eq : Entry s D (su s k) Y B q) (tl : Tail s f n W E r G S D j) :
    ∃ R, Entry s R k X A p ∧ Tail s f n W E r G S R i := by
  obtain ⟨R,det,ep,keep⟩ := insert h tl.1 k X A p
  have ne {z l} (nz : Num s z) (iz : s.mem i z) (zl : Graph s f z l) : l ≠ k := by
    intro lk
    obtain rfl := (iso.2.2.2 _ _ _ _ nz ni zl ik).1.mpr lk
    exact h.mem_irrefl _ iz
  refine ⟨R,ep,det,?_⟩
  intro z l zn le zl
  have nz := Ray.numLt h nn zn
  rcases le with rfl|iz
  · obtain rfl := (iso.2.2.2 _ _ _ _ ni ni ik zl).1.mp rfl
    have sk : Graph s f j (su s k) := (iso.1.2.2.2 _ _ _ _ ni sj ik).mpr rfl
    exact ⟨X,A,p,Y,B,q,ep,keep _ _ _ _ (ne (succNum h ni sj) (succMem sj) sk) eq,
      ac,fx,nx,bp,bq,ln⟩
  · have jz := (numGood h nz).2.2.1 _ _ iz sj
    obtain ⟨T,F,u,V,O,v,e1,e2,rest⟩ := tl.2 _ _ zn jz zl
    obtain ⟨w,sw⟩ := h.adjoin z z
    have sl : Graph s f w (su s l) := (iso.1.2.2.2 _ _ _ _ nz sw zl).mpr rfl
    exact ⟨T,F,u,V,O,v,keep _ _ _ _ (ne nz iz zl) e1,
      keep _ _ _ _ (ne (succNum h nz sw) ((sw _).mpr (.inl iz)) sl) e2,rest⟩

end ZF.Restore
