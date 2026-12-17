import ZF.StabTests

/-! Transport a fixed tuple of test vertices by an actual group element
to perform all incidence tests simultaneously. -/
namespace ZF.Stab
open Stage Ray Tower
variable {M : Type} (s : Str M)

def Simultaneous (G W E F Q : M) :=
  ∀ D, Tower.Fin s W D → Tower.Sub s F D → ∃ a, s.mem a G ∧
    ∀ w q, Graph s Q w q → ∃ p, Graph s a q p ∧ Test s E D w p

variable {s} {N L C R J W E U V n F D Q T G A : M}

lemma simultaneous (h : Models s) (b : Built s N L C R J W E)
    (ag : Automorphisms s W E G A) (t : Tail s W U) (wd : Widen s W n U V)
    (ff : Tower.Fin s W F) (fv : Tower.Sub s F V)
    (tp : Tuple s W E U F F Q T) : Simultaneous s G W E F Q := by
  intro D fd fs
  obtain ⟨P,S,fp⟩ := tuple h b t wd fd ff fv fs
  obtain ⟨ft,_,it,_,_,qt,iq⟩ := tp
  obtain ⟨sf,_,is',_,dom,ps,ip⟩ := fp
  obtain ⟨B,hb⟩ := TreeRec.pairBox h T S
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z B ∧
    ∃ w q p, z = s.pair q p ∧ Graph s Q w q ∧ Graph s P w p := by separate_fo h
  have link (q p) (e : Graph s f q p) : ∃ w, Graph s Q w q ∧ Graph s P w p := by
    obtain ⟨_,w,q',p',eq,wq,wp⟩ := (hf _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨w,wq,wp⟩
  have iso : FinPartial s W E f := by
    refine ⟨?_,?_,?_⟩
    · intro z e
      obtain ⟨_,w,q,p,rfl,wq,wp⟩ := (hf _).mp e
      obtain ⟨_,qu,aq,_⟩ := qt _ _ wq
      obtain ⟨_,pu,ap,_⟩ := ps _ _ wp
      exact ⟨q,p,rfl,ft.1 _ qu,sf.1 _ pu,aq.col h ap⟩
    · intro q p r t' qp rt
      obtain ⟨w,wq,wp⟩ := link _ _ qp
      obtain ⟨v,vr,vt⟩ := link _ _ rt
      exact ⟨(iq _ _ _ _ wq vr).symm.trans (ip _ _ _ _ wp vt),
        iff_of_false (it _ _ (qt _ _ wq).2.1 (qt _ _ vr).2.1)
          (is' _ _ (ps _ _ wp).2.1 (ps _ _ vt).2.1)⟩
    · obtain ⟨K,hk,tk,sk⟩ := finUnion h ft sf
      refine ⟨K,hk,?_⟩
      intro q p qp
      obtain ⟨w,wq,wp⟩ := link _ _ qp
      exact ⟨tk _ (qt _ _ wq).2.1,sk _ (ps _ _ wp).2.1⟩
  obtain ⟨a,ha,fa⟩ := finiteExtension h b ag f iso
  refine ⟨a,ha,?_⟩
  intro w q wq
  obtain ⟨p,wp⟩ := dom _ (qt _ _ wq).1
  exact ⟨p,fa _ ((hf _).mpr ⟨hb _ _ (qt _ _ wq).2.1 (ps _ _ wp).2.1,
    w,q,p,rfl,wq,wp⟩),(ps _ _ wp).2.2⟩

end ZF.Stab
