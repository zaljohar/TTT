import ZF.RamseyTests

/-! Internal finite unions and common bounds for individual tests. -/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} {s : Str M} {N X Y Z F G T P p : M}

theorem finite_empty (s : Str M) : Finite s s.zero := fun _ hz _ => hz

theorem Finite.adjoin (hf : Finite s F)
    (hg : ∀ z, s.mem z G ↔ s.mem z F ∨ z = p) : Finite s G := by
  intro I hz add
  have fg : Sub s F G := fun z e => (hg _).mpr (.inl e)
  have fi := hf I hz (fun x y z hx xf hy => add _ _ _ hx
    (fun w ew => fg w (xf w ew)) (fg _ hy))
  exact add F p G fi fg ((hg _).mpr (.inr rfl)) hg

theorem Finite.union (h : Models s) (hf : Finite s F) (hg : Finite s G)
    (hz : ∀ z, s.mem z Z ↔ s.mem z F ∨ s.mem z G) : Finite s Z := by
  obtain ⟨A,hA⟩ := h.power G
  obtain ⟨I,hI⟩ : ∃ I, ∀ X, s.mem X I ↔ s.mem X A ∧
      ∃ Y, Finite s Y ∧ ∀ z, s.mem z Y ↔ s.mem z F ∨ s.mem z X := by separate_fo h
  have base : s.mem s.zero I := by
    refine (hI _).mpr ⟨(hA _).mpr (fun z e => (h.empty z e).elim),F,hf,fun z => ?_⟩
    exact ⟨Or.inl,fun e => e.elim id (fun e => (h.empty z e).elim)⟩
  have gi : s.mem G I := by
    apply hg I base
    intro X p W hx xg hp hw
    obtain ⟨_,Y,fy,hy⟩ := (hI _).mp hx
    obtain ⟨V,hv⟩ := h.adjoin Y p
    refine (hI _).mpr ⟨(hA _).mpr (fun z e => ((hw z).mp e).elim (xg z)
      (fun eq => eq.symm ▸ hp)),V,Finite.adjoin fy hv,fun z => ?_⟩
    rw [hv,hy,hw,or_assoc]
  obtain ⟨_,Y,fy,hy⟩ := (hI _).mp gi
  exact h.ext (fun z => (hy z).trans (hz z).symm) ▸ fy

def Bounded (s : Str M) (N T P : M) :=
  ∀ p, s.mem p T → ∃ n, Num s n ∧
    ∀ f g, Tuple s N N f → Tuple s N N g → Prefix s n f g →
      (Graph s P f p ↔ Graph s P g p)

theorem common_bound (h : Models s) (hf : Finite s F)
    (ft : Sub s F T) (bd : Bounded s N T P) : ∃ n, Num s n ∧ Local s N F n P := by
  obtain ⟨A,hA⟩ := h.power F
  obtain ⟨I,hI⟩ : ∃ I, ∀ X, s.mem X I ↔ s.mem X A ∧
      ∃ n, Num s n ∧ Local s N X n P := by separate_fo h
  have base : s.mem s.zero I := (hI _).mpr ⟨(hA _).mpr (fun z e => (h.empty z e).elim),
    s.zero,numZero s,fun _ _ _ _ _ p hp => (h.empty p hp).elim⟩
  apply ((hI _).mp (hf I base ?_)).2
  intro X p Y hx xf hp hy
  obtain ⟨_,n,nn,ln⟩ := (hI _).mp hx
  obtain ⟨m,nm,lm⟩ := bd p (ft p hp)
  have upper : ∃ k, Num s k ∧ Sub s n k ∧ Sub s m k := by
    rcases comparable h nn nm with le|lt
    · exact ⟨m,nm,fun i hi => strip (numGood h nm).1 le hi,fun _ => id⟩
    · exact ⟨n,nn,fun _ => id,fun i hi => (numGood h nn).1 _ _ lt hi⟩
  obtain ⟨k,nk,sn,sm⟩ := upper
  refine (hI _).mpr ⟨(hA _).mpr (fun z e => ((hy z).mp e).elim (xf z)
     (fun eq => eq.symm ▸ hp)),k,nk,fun f g tf tg pf q hq => ?_⟩
  rcases (hy q).mp hq with eq|eq
  · exact ln _ _ tf tg (fun i x hi => pf i x (sn _ hi)) q eq
  · subst q
    exact lm _ _ tf tg (fun i x hi => pf i x (sm _ hi))

end ZF.Ramsey
