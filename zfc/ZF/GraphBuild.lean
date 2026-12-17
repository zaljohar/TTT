import ZF.GraphEdges

/-! Address inclusions for all internal times and the assembled graph. -/
namespace ZF.Ray
open Stage

variable {M : Type} {s : Str M} {N B C F S W E : M}

theorem Built.omega (b : Built s N B C F S W E) : Omega s N := b.1
theorem Built.powers (b : Built s N B C F S W E) : Iterates s N (PowerStep s) B := b.2.1
theorem Built.palette (b : Built s N B C F S W E) : Palette s N B C := b.2.2.1
theorem Built.addresses (b : Built s N B C F S W E) : Iterates s N (AddressStep s C) F :=
  b.2.2.2.1
theorem Built.slices (b : Built s N B C F S W E) : SliceGraph s N C F S := b.2.2.2.2.1
theorem Built.vertices (b : Built s N B C F S W E) : Vertices s N C F W := b.2.2.2.2.2.1
theorem Built.edges (b : Built s N B C F S W E) : Edges s W E := b.2.2.2.2.2.2.1
theorem Built.spec (b : Built s N B C F S W E) : AddressSpec s N C F := b.2.2.2.2.2.2.2

theorem numLt (h : Models s) {i j : M} (ni : Num s i) (hj : s.mem j i) : Num s j := by
  obtain ⟨X,hX⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z X ∧
      ∀ y, s.mem y z → s.mem y X := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hX _).mpr (numZero s),fun y hy => (h.empty y hy).elim⟩,?_⟩
    intro a ha
    obtain ⟨na,ht⟩ := (hA a).mp ha
    obtain ⟨k,hk⟩ := h.adjoin a a
    refine ⟨k,(hA k).mpr ⟨(hX k).mpr (succNum h ((hX a).mp na) hk),?_⟩,hk⟩
    intro y hy
    rcases (hk y).mp hy with hey|rfl
    · exact ht _ hey
    · exact na
  exact (hX j).mp (((hA i).mp (ni A ind)).2 j hj)

theorem splitNum (h : Models s) {i : M} (ni : Num s i) :
    i = s.zero ∨ ∃ j, Num s j ∧ Succ s j i := by
  obtain ⟨X,hX⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z X ∧
      (z = s.zero ∨ ∃ j, s.mem j X ∧ Succ s j z) := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hX _).mpr (numZero s),.inl rfl⟩,?_⟩
    intro a ha
    have na := ((hA a).mp ha).1
    obtain ⟨k,hk⟩ := h.adjoin a a
    exact ⟨k,(hA k).mpr ⟨(hX k).mpr (succNum h ((hX a).mp na) hk),.inr ⟨a,na,hk⟩⟩,hk⟩
  simpa only [hX] using ((hA i).mp (ni A ind)).2

theorem Built.time {i c a d : M} (b : Built s N B C F S W E) (h : Models s)
    (hx : s.mem (Point s i c a d) W) :
    Num s i ∧ s.mem c C ∧ ∃ D, Graph s F i D ∧ s.mem a D ∧ Sub s d D := by
  obtain ⟨j,hj,D,hd,t,z,A,ht,hz,hA,he⟩ := (b.vertices _).mp hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (point_inj h).mp he
  exact ⟨(b.omega _).mp hj,ht,D,hd,hz,hA⟩

theorem Built.point {i c a d D : M} (b : Built s N B C F S W E)
    (ni : Num s i) (hd : Graph s F i D) (hc : s.mem c C) (ha : s.mem a D) (hs : Sub s d D) :
    s.mem (Point s i c a d) W :=
  (b.vertices _).mpr ⟨i,(b.omega _).mpr ni,D,hd,c,a,d,hc,ha,hs,rfl⟩

theorem Built.earlier {i j c a d D : M} (b : Built s N B C F S W E)
    (h : Models s) (ni : Num s i) (hd : Graph s F i D)
    (hx : s.mem (Point s j c a d) W) (hj : s.mem j i) : s.mem (Point s j c a d) D := by
  obtain ⟨k,_,ht⟩ := (b.vertices _).mp hx
  obtain rfl := point_time h rfl ht
  exact (b.spec i D ((b.omega i).mpr ni) hd _).mpr (.inr ⟨j,hj,ht⟩)

theorem point_not_num (h : Models s) (i c b A : M) : ¬ Num s (Point s i c b A) := by
  intro nn
  rcases (numGood h nn).2.1 with he|he
  · exact h.pair_ne_zero _ _ he.symm
  · have hh := (h.kap i (s.pair c (s.pair b A)) s.zero).mp he
    rcases hh with hs|hs <;> exact h.empty _ ((hs i).mpr (.inl rfl))

theorem addressSpec (h : Models s) (hn : Omega s N)
    (it : Iterates s N (AddressStep s C) F) : AddressSpec s N C F := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧
      ∀ D, Graph s F i D → ∀ x,
        s.mem x D ↔ s.mem x N ∨ ∃ j, s.mem j i ∧ AtTime s C F j x := by separate_fo h
  have ind : Ind s A := by
    constructor
    · refine (hA _).mpr ⟨(hn _).mpr (numZero s),fun D hd x => ?_⟩
      rw [(it.2.2.1 D).mp hd]
      simp [h.empty]
    · intro i hi
      obtain ⟨ni,ha⟩ := (hA i).mp hi
      have nu := (hn i).mp ni
      obtain ⟨k,hk⟩ := h.adjoin i i
      refine ⟨k,(hA _).mpr ⟨(hn k).mpr (succNum h nu hk),fun D hD x => ?_⟩,hk⟩
      obtain ⟨U,hU⟩ := getAddr it nu
      have he := (it.2.2.2 i k U D nu hk hU).mp hD
      rw [he x,ha U hU x]
      constructor
      · rintro ((hx|⟨j,hj,ht⟩)|hs)
        · exact .inl hx
        · exact .inr ⟨j,(hk j).mpr (.inl hj),ht⟩
        · exact .inr ⟨i,succMem hk,U,hU,hs⟩
      · rintro (hx|⟨j,hj,ht⟩)
        · exact .inl (.inl hx)
        rcases (hk j).mp hj with hj|rfl
        · exact .inl (.inr ⟨j,hj,ht⟩)
        · obtain ⟨L,hL,hs⟩ := ht
          exact .inr (uniqueAddr it nu hL hU ▸ hs)
  exact fun i D hi => ((hA i).mp ((hn i).mp hi A ind)).2 D

theorem Built.disjoint (b : Built s N B C F S W E) (h : Models s) {i D x : M}
    (ni : Num s i) (hd : Graph s F i D) (hx : Slice s C i D x) : ¬ s.mem x D := by
  obtain ⟨c,a,U,_,_,_,rfl⟩ := hx
  intro hm
  rcases (b.spec i D ((b.omega i).mpr ni) hd _).mp hm with hn|⟨j,hj,ht⟩
  · exact point_not_num h _ _ _ _ ((b.omega _).mp hn)
  · obtain rfl := point_time h rfl ht
    exact h.mem_irrefl i hj

def HasGraph (s : Str M) := ∃ N B C F S W E, Built s N B C F S W E

theorem build (h : Models s) : HasGraph s := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨B,hb⟩ := tower h N
  obtain ⟨C,hc⟩ := palette h N B
  obtain ⟨F,hf⟩ := addresses h N C
  obtain ⟨S,hs⟩ := sliceGraph h hn hf
  obtain ⟨W,hw⟩ := vertices h hn hf hs
  obtain ⟨E,he⟩ := edges h W
  exact ⟨N,B,C,F,S,W,E,hn,hb,hc,hf,hs,hw,he,addressSpec h hn hf⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def graphSentence : Sentence HasGraph := by reify_fo
theorem graph_closed : graphSentence.form.Closed := by check_fo_closed

theorem graph_proved : Proves ZFC graphSentence.form := by
  apply complete
  intro M _ s hs v
  exact (graphSentence.correct s v).mpr (build hs)

theorem graph_pure : Proves PureZFC (purify graphSentence.form) :=
  (pure_iff _).mpr graph_proved

end ZF.Ray
