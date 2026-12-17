import ZF.EstimateBase

/-! A single moving bound works for every skip pattern. Whenever the
number of retained labels through a exceeds n, the colours visible at
distance n have indices strictly below a, except for the countable
default palette. -/
namespace ZF.Estimate
open Stage Tower Orbit Ray Restore
variable {M : Type} {s : Str M}
  {N L C D J W E I P X H n U a k m K G A S F : M}

theorem visible (h : Models s) (b : Built s N L C D J W E)
    (cp : Counts s I P) (reg : Region s W P X) (ball : Balls s W X H)
    (nn : Num s n) (hu : Graph s H n U)
    (na : Num s a) (sk : Succ s k a) (am : Graph s P a m) (nm : s.mem n m)
    (kk : Graph s L k K) :
    ∃ V, (∀ x c, s.mem x U → Col s x c → s.mem c V) ∧ Embeds s V K := by
  have sub := (ball.tail h b (regionTail h reg) nn hu).1
  obtain ⟨V,hv⟩ : ∃ V, ∀ c, s.mem c V ↔ s.mem c C ∧
      ∃ x, s.mem x U ∧ Col s x c := by separate_fo h
  refine ⟨V,fun x c hx hc => (hv _).mpr ⟨hc.in_palette h b.vertices (sub _ hx),x,hx,hc⟩,
    visible_embed h b k K V (numLt h na (succMem sk)) kk ?_ (fun _ e => ((hv _).mp e).1)⟩
  intro c i vc ca _ _
  obtain ⟨_,x,hx,cx⟩ := (hv _).mp vc
  have xw := sub _ hx
  have pos : Position s x i s.zero := ⟨c,cx,ca⟩
  have ni := (pos.num h b xw).1
  obtain ⟨r,hr⟩ := cp.2.1 _ ni
  have ir := (hr _).mpr rfl
  have rn := (ballLevel h b (profile h b.omega cp) reg ball nn hu xw pos ir
    (plusLeftZero h nn)).mp hx
  rcases comparable h na ni with ai|ia
  · have mr := countMono h cp na ni am ir ai
    have mn := leTrans h nn mr rn
    exact (h.mem_irrefl _ (strip (numGood h nn).1 mn nm)).elim
  · exact ((sk _).mp ia).symm

theorem decrease (h : Models s) (cp : Counts s I P)
    {i : M} (sn : Succ s n i) (na : Num s a) (sk : Succ s k a)
    (am : Graph s P a m) (im : s.mem i m) :
    ∃ d r, Succ s d k ∧ Graph s P k r ∧ s.mem n r := by
  have nk := numLt h na (succMem sk)
  obtain ⟨r,hr⟩ := cp.2.1 _ nk
  have kr := (hr _).mpr rfl
  have nr : s.mem n r := by
    rcases count_step h cp nk sk kr am with ⟨_,sr⟩|⟨_,rfl⟩
    · exact strip (numGood h (count_num h cp nk kr)).1 ((sr _).mp im).symm (succMem sn)
    · exact (numGood h (count_num h cp nk kr)).1 _ _ im (succMem sn)
  rcases splitNum h nk with rfl|⟨d,_,sd⟩
  · obtain rfl := (cp.2.2.1 _).mp kr
    exact (h.empty _ nr).elim
  · exact ⟨d,r,sd,kr,nr⟩

theorem sequence_of_entry (h : Models s) (fam : Tower.Family s G W A S K)
    (e : Graph s K X F) : Tower.Sequence s G S X A F := by
  obtain ⟨_,_,_,eq,sf⟩ := (fam.2.2.1 _).mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact sf

end ZF.Estimate
