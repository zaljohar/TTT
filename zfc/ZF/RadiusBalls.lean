import ZF.RadiusBase

namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M} {N L C D J W E G A X H U V F T n m i k l x y : M}

theorem Built.existsAt (b : Built s N L C D J W E) (h : Models s)
    (ni : Num s i) (nk : Num s k) : ∃ x, s.mem x W ∧ Position s x i k := by
  have hd := (b.addresses.2.2.1 N).mpr rfl
  have hz := (b.omega _).mpr (numZero s)
  exact ⟨_,b.point (numZero s) hd (b.base ni nk) hz (fun _ e => (h.empty _ e).elim),
    _,⟨_,_,_,rfl⟩,.inl rfl⟩

theorem Tail.inv (t : Tail s W U) (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) : Tower.Invariant s G W A U := by
  refine ⟨t.1,?_⟩
  intro g x y hg hx hy a
  obtain ⟨i,k,_,_,c,hc,ca⟩ := b.position (t.1 _ hx)
  have co := (((ag.1 _).mp hg).entry h ((ag.2 _ _ _).mp a).2).2.2 c
  exact t.2 x y i k k hx hy ⟨c,hc,ca⟩ ⟨c,co.mp hc,ca⟩ (.inl rfl)

theorem Widen.next (w : Widen s W n U V) (h : Models s) (b : Built s N L C D J W E)
    (t : Tail s W U) (hx : s.mem x V) :
    ∃ c, s.mem c C ∧ (∀ y, s.mem y W → Col s y c → s.mem y U) ∧
      ∀ d, Col s x d → Allow s c d := by
  obtain ⟨_,i,k,l,z,⟨d,hd,da⟩,sc,⟨c,hc,ca⟩,hz⟩ := (w _).mp hx
  refine ⟨c,hc.in_palette h b.vertices (t.1 _ hz),
    fun y hy cy => t.2 _ _ i l l hz hy ⟨c,hc,ca⟩ ⟨c,cy,ca⟩ (.inl rfl),?_⟩
  intro a ha
  obtain rfl := hd.unique h ha
  exact ⟨i,l,k,ca,da,.inr sc⟩

theorem Widen.sub (w : Widen s W n U V) (h : Models s) (b : Built s N L C D J W E)
    (t : Tail s W U) : Tower.Sub s U V := by
  intro x hx
  obtain ⟨i,k,ni,nk,px⟩ := b.position (t.1 _ hx)
  obtain ⟨l,sl⟩ := h.adjoin k k
  obtain ⟨y,hy,py⟩ := b.existsAt h ni (succNum h nk sl)
  exact (w x).mpr ⟨t.1 _ hx,i,k,l,y,px,sl,py,t.2 _ _ _ _ _ hx hy px py (.inr sl)⟩

theorem Widen.tail (w : Widen s W n U V) (h : Models s) (b : Built s N L C D J W E)
    (t : Tail s W U) : Tail s W V := by
  refine ⟨fun x hx => ((w x).mp hx).1,?_⟩
  intro x y i k l hx hy px py kl
  obtain ⟨_,j,a,c,z,px',sc,pz,hz⟩ := (w x).mp hx
  obtain ⟨rfl,rfl⟩ := px.unique h px'
  rcases kl with rfl|sl
  · exact (w y).mpr ⟨hy,i,k,c,z,py,sc,pz,hz⟩
  · obtain rfl := succEq h sc sl
    exact w.sub h b t y (t.2 _ _ _ _ _ hz hy pz py (.inl rfl))

theorem Widen.neighbour (w : Widen s W n U V) (h : Models s) (b : Built s N L C D J W E)
    (t : Tail s W U) (hx : s.mem x U) (hy : s.mem y W) (e : Edge s E x y) : s.mem y V := by
  obtain ⟨i,k,_,_,c,hc,ca⟩ := b.position (t.1 _ hx)
  obtain ⟨j,l,_,_,d,hd,da⟩ := b.position hy
  obtain ⟨rfl,kl⟩ := (allow_at h ca da).mp (Extend.may_touch h b.edges hc hd e)
  rcases kl with sl|sk
  · exact w.sub h b t y (t.2 x y _ _ _ hx hy ⟨c,hc,ca⟩ ⟨d,hd,da⟩ (.inr sl))
  · exact (w y).mpr ⟨hy,i,l,k,x,⟨d,hd,da⟩,sk,⟨c,hc,ca⟩,hx⟩

theorem Balls.tail (a : Balls s W X H) (h : Models s) (b : Built s N L C D J W E)
    (t : Tail s W X) (nn : Num s n) (hu : Graph s H n U) : Tail s W U := by
  obtain ⟨R,hR⟩ : ∃ R, ∀ i, s.mem i R ↔ s.mem i N ∧ ∀ Y, Graph s H i Y → Tail s W Y := by
    separate_fo h
  suffices s.mem n R from ((hR _).mp this).2 _ hu
  apply nn
  refine ⟨(hR _).mpr ⟨(b.omega _).mpr (numZero s),fun Y e => ((a.2.2.1 Y).mp e).symm ▸ t⟩,?_⟩
  intro i hi
  obtain ⟨im,ih⟩ := (hR _).mp hi
  have ni := (b.omega _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  obtain ⟨Y,hY⟩ := a.2.1 _ ni
  have gy := (hY _).mpr rfl
  exact ⟨j,(hR _).mpr ⟨(b.omega _).mpr (succNum h ni sj),fun Z e =>
    Widen.tail ((a.2.2.2 _ _ _ _ ni sj gy).mp e) h b (ih _ gy)⟩,sj⟩

end ZF.Ray
