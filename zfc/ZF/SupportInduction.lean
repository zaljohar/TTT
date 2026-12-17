import ZF.SupportAtomic

/-!
# Finite support for each internally generated formula

An implication uses a common refinement of its two supports. An
existential uses the support supplied for its body at a single dummy
extension of the base assignment. Each actual witness is then transported
through the permutation at the binder rank. No infinite intersection of
stabilizers is necessary.
-/
namespace ZF.Code.Support
variable {M : Type} {s : Str M} {H b u a E m k p q L T I : M}

lemma local_imp (cover : Cover s b I)
    (left : Local s b u a E T I m p) (right : Local s b u a E T I m q)
    (eval : ∀ w, s.mem w a →
      (Sat s T m w (impF s p q) ↔ (Sat s T m w p → Sat s T m w q))) :
    Local s b u a E T I m (impF s p q) := by
  obtain ⟨K,hK,lk⟩ := left
  obtain ⟨L,hL,ll⟩ := right
  obtain ⟨W,hW,sk,sl⟩ := cover.2 K L hK hL
  refine ⟨W,hW,?_⟩
  intro J G S A hj sub frame base hb
  obtain ⟨F,hF,pf⟩ := lk J G S A hj (fun i hi => sub i (sk i hi)) frame base hb
  obtain ⟨D,hD,pd⟩ := ll J G S A hj (fun i hi => sub i (sl i hi)) frame base hb
  obtain ⟨B,hB,bf,bd⟩ := frame.1.2.2 F D hF hD
  refine ⟨B,hB,?_⟩
  intro g w w' hg hw hw' near
  exact (eval w hw).trans ((imp_congr (pf g w w' (bf g hg) hw hw' near)
    (pd g w w' (bd g hg) hw hw' near)).trans (eval w' hw').symm)

lemma local_ex (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (cover : Cover s b I)
    (hm : (store s b).env m) (hk : (store s b).num k)
    (body : Local s b u a E T I (put s k m) q)
    (eval : ∀ w, s.mem w a →
      (Sat s T m w (Shift.annEx s k q) ↔ ∃ x d, s.mem x u ∧
       Push s (store s b) (tables s u s.zero a s.zero s.zero) w x d ∧ Sat s T (put s k m) d q)) :
    Local s b u a E T I m (Shift.annEx s k q) := by
  obtain ⟨K,hK,lk⟩ := body
  obtain ⟨L,hL,kL⟩ := cover.1 k hk
  obtain ⟨W,hW,sk,sl⟩ := cover.2 K L hK hL
  refine ⟨W,hW,?_⟩
  intro J G S A hj sub frame base hb
  have perm := (frame.2 k hk (sub k (sl k kL))).1
  have bv := (full base).mp hb
  obtain ⟨r,hr⟩ := bv.2.1 _ (Shift.nz sy)
  obtain ⟨base',b'⟩ := full.pushVal (r := s.zero) (t := s.zero) (l := s.zero)
    h sy hb (bv.typed h hr).2
  obtain ⟨F,hF,pf⟩ := lk J G S A hj (fun i hi => sub i (sk i hi)) frame base' b'.1
  refine ⟨F,hF,?_⟩
  intro g w w' hg hw hw' near
  have bij := perm g (frame.1.2.1 F hF g hg)
  refine (eval w hw).trans (Iff.trans ⟨?_,?_⟩ (eval w' hw').symm)
  · rintro ⟨x,d,hx,pw,truth⟩
    obtain ⟨y,hy,act⟩ := bij.1 x hx
    obtain ⟨d',pw'⟩ := full.pushVal (r := s.zero) (t := s.zero) (l := s.zero) h sy hw' hy
    have step := near_push sy full hm hk near act b' pw pw'
    exact ⟨y,d',hy,pw',(pf g d d' hg pw.1 pw'.1 step).mp truth⟩
  · rintro ⟨y,d',hy,pw',truth⟩
    obtain ⟨x,hx,act⟩ := bij.2.1 y hy
    obtain ⟨d,pw⟩ := full.pushVal (r := s.zero) (t := s.zero) (l := s.zero) h sy hw hx
    have step := near_push sy full hm hk near act b' pw pw'
    exact ⟨x,d,hx,pw,(pf g d d' hg pw.1 pw'.1 step).mpr truth⟩

/-- A single internal separation of triples performs the support induction.
The formulas appearing here may have any depth in the ambient model. -/
theorem local_all (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (hl : ExactLab s b H L)
    (ev : TypedTruth s b u a E L T) (cover : Cover s b I) :
    ∀ m p q, Annot.lab s L m p q → Local s b u a E T I m q := by
  obtain ⟨X,hX⟩ : ∃ X, ∀ z, s.mem z X ↔ s.mem z L ∧
      ∃ m p q, z = c s m (c s p q) ∧ Local s b u a E T I m q := by separate_fo h
  have get {m p q} (hx : Annot.lab s X m p q) :
      Annot.lab s L m p q ∧ Local s b u a E T I m q := by
    obtain ⟨hp,m',p',q',eq,he⟩ := (hX _).mp hx
    obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
    exact ⟨hp,he⟩
  have add {m p q} (hp : Annot.lab s L m p q) (he : Local s b u a E T I m q) :
      Annot.lab s X m p q := (hX _).mpr ⟨hp,m,p,q,rfl,he⟩
  have closed : Annot.Rules s b X := by
    obtain ⟨hb,he,hm,hi,hx⟩ := ev
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro m hme
      obtain ⟨bot,eval⟩ := hb m hme
      exact add bot (local_bot sy cover eval)
    · intro m i j k qi qj
      obtain ⟨eq,eval⟩ := he m i j k qi qj
      exact add eq (local_eq h sy full cover qi qj eval)
    · intro m i j k qi qj
      obtain ⟨mem,eval⟩ := hm m i j k qi qj
      exact add mem (local_mem h sy full cover qi qj eval)
    · intro m p q i j xi xj
      obtain ⟨lp,ep⟩ := get xi
      obtain ⟨lq,eq⟩ := get xj
      obtain ⟨imp,eval⟩ := hi _ _ _ _ _ lp lq
      exact add imp (local_imp cover ep eq eval)
    · intro m p k i hm hk xi
      obtain ⟨lp,ep⟩ := get xi
      obtain ⟨ex,eval⟩ := hx _ _ _ _ hm hk lp
      exact add ex (local_ex h sy full cover hm hk ep eval)
  exact fun _ _ _ hp => (get (hl.2.2 X closed _ hp)).2

end ZF.Code.Support
