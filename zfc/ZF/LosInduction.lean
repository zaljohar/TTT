import ZF.LosExists

/-!
The induction is a single instance of Separation over the exact annotation
table. In particular there is no external bound on the depth of a formula.
-/
namespace ZF.Code.Los.Frame
open Stage Product Support Ultra Cyl
variable {M : Type} {s : Str M} {H b I G U X V F Q P B A a C L T : M}
variable (r : Los.Frame s H b I G U X V F Q P B A a C L T)
include r

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem los : ∀ m p q, Annot.lab s L m p q →
    Uniform s b I G X V A a L m q ∧ Transfer s b U X V P A a C L T m q := by
  have h : Models s := r.mod
  obtain ⟨Y,hY⟩ : ∃ Y, ∀ z, s.mem z Y ↔ s.mem z L ∧ ∃ m p q,
      z = c s m (c s p q) ∧ Uniform s b I G X V A a L m q ∧
        Transfer s b U X V P A a C L T m q := by separate_fo h
  have get {m p q} (hy : Annot.lab s Y m p q) :
      Annot.lab s L m p q ∧ Uniform s b I G X V A a L m q ∧
        Transfer s b U X V P A a C L T m q := by
    obtain ⟨hp,m',p',q',eq,he⟩ := (hY _).mp hy
    obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
    exact ⟨hp,he⟩
  have add {m p q} (hp : Annot.lab s L m p q)
      (he : Uniform s b I G X V A a L m q ∧ Transfer s b U X V P A a C L T m q) :
      Annot.lab s Y m p q := (hY _).mpr ⟨hp,m,p,q,rfl,he⟩
  have closed : Annot.Rules s b Y := by
    obtain ⟨hb,he,hm,hi,hx⟩ := r.lab.2.1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro m hv
      exact add (hb _ hv) (r.bot_step hv)
    · intro m i j k qi qj
      exact add (he _ _ _ _ qi qj) (r.eq_step qi qj)
    · intro m i j k qi qj
      exact add (hm _ _ _ _ qi qj) (r.mem_step qi qj)
    · intro m p q i j xi xj
      obtain ⟨lp,up,tp⟩ := get xi
      obtain ⟨lq,uq,tq⟩ := get xj
      exact add (hi _ _ _ _ _ lp lq) (r.imp_step lp lq up uq tp tq)
    · intro m p k i hm hk xi
      obtain ⟨lp,up,tp⟩ := get xi
      exact add (hx _ _ _ _ hm hk lp)
        ⟨r.uniform_ex hm hk lp up,r.transfer_ex hm hk lp up tp⟩
  exact fun _ _ _ hp => (get (r.lab.2.2 Y closed _ hp)).2

end ZF.Code.Los.Frame
