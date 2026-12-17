import ZF.QuotientWitness
/-!
Extensionality is preserved in the internal full ultraproduct. The proof
only uses the established transfer properties, so it also holds for a
smaller class of representatives satisfying those properties.
-/
namespace ZF.Product
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Link (R i x y : M) := s.mem (s.pair i (s.pair x y)) R

def ExtAt (X R i : M) := ∀ y z, s.mem y X → s.mem z X →
  (∀ x, s.mem x X → (Link s R i x y ↔ Link s R i x z)) → y = z

def ExtOn (Q E : M) := ∀ A B, s.mem A Q → s.mem B Q →
  (∀ D, s.mem D Q → (Graph s E D A ↔ Graph s E D B)) → A = B

def Divides (R f g i x : M) := ∃ y z, Graph s f i y ∧ Graph s g i z ∧
  ¬ (Link s R i x y ↔ Link s R i x z)

def ExtTransfer := ∀ I U X F Q p R E, IsUltra s I U → Family s I F →
  (∀ f, s.mem f F → MapInto s I X f) → Atomic s I U F Q p →
  TransferEx s X U F → Reads s I U Q p R E → Large s U (ExtAt s X R) → ExtOn s Q E

variable {s} {I U X F Q p R E f g k : M}

theorem large_not (hu : IsUltra s I U) {P : M → Prop}
    (defP : ∃ A, ∀ i, s.mem i A ↔ s.mem i I ∧ P i) (neg : ¬ Large s U P) :
    Large s U (fun i => ¬ P i) := by
  obtain ⟨A,ha⟩ := defP
  have sub : Sub s A I := fun i hi => ((ha i).mp hi).1
  obtain ⟨B,hb,eb⟩ := (hu.2 A sub).resolve_left (fun a => neg ((large_iff hu.1 ha).mpr a))
  exact ⟨B,hb,fun i hi e => ((eb i).mp hi).2 ((ha _).mpr ⟨hu.1.2.1 _ hb _ hi,e⟩)⟩

theorem large_iff_of_iff (hu : IsUltra s I U) {P D : M → Prop}
    (dp : ∃ A, ∀ i, s.mem i A ↔ s.mem i I ∧ P i)
    (dd : ∃ A, ∀ i, s.mem i A ↔ s.mem i I ∧ D i) (e : Large s U P ↔ Large s U D) :
    Large s U (fun i => P i ↔ D i) := by
  by_cases h : Large s U P
  · exact Large.combine hu.1 h (e.mp h) (fun _ _ a b => ⟨fun _ => b,fun _ => a⟩)
  · exact Large.combine hu.1 (large_not hu dp h) (large_not hu dd (e.not.mp h))
      (fun _ _ a b => ⟨fun t => (a t).elim,fun t => (b t).elim⟩)

theorem distinguish (h : Models s) (hu : IsUltra s I U)
    (hf : MapInto s I X f) (hg : MapInto s I X g)
    (tr : TransferEx s X U F) (ext : Large s U (ExtAt s X R)) (diff : ¬ EqualMod s U f g) :
    ∃ k, s.mem k F ∧ Large s U (fun i => ∃ x, Graph s k i x ∧ Divides s R f g i x) := by
  obtain ⟨P,hP⟩ := pairBox h I X
  obtain ⟨D,hD⟩ : ∃ D, ∀ t, s.mem t D ↔ s.mem t P ∧
      ∃ i x, t = s.pair i x ∧ Divides s R f g i x := by separate_fo h
  have nd : Large s U (fun i => ¬ SameAt s f g i) := by
    apply large_not hu _ diff
    separate_fo h
  have found : Large s U (AnyAt s X D) := by
    apply Large.combine hu.1 ext nd
    intro i hi he hd
    obtain ⟨y,fy⟩ := hf.1.1 i hi
    obtain ⟨z,gz⟩ := hg.1.1 i hi
    have hne : ∃ x, s.mem x X ∧ ¬ (Link s R i x y ↔ Link s R i x z) := by
      by_contra no
      have e := he y z (MapInto.entry h hf fy).2 (MapInto.entry h hg gz).2
        (fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩)
      subst z
      exact hd ⟨y,fy,gz⟩
    obtain ⟨x,hx,n⟩ := hne
    exact ⟨x,hx,(hD _).mpr ⟨hP i x hi hx,i,x,rfl,y,z,fy,gz,n⟩⟩
  obtain ⟨a,ha,B,hb,hv⟩ := (tr D).mp found
  refine ⟨a,ha,B,hb,?_⟩
  intro i hi
  obtain ⟨x,ax,dx⟩ := hv i hi
  obtain ⟨_,j,u,e,v⟩ := (hD _).mp dx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨x,ax,v⟩

theorem ext_transfer (h : Models s) : ExtTransfer s := by
  intro I U X F Q p R E hu family maps atom tr reads ext A B ha hb cols
  obtain ⟨hq,hp,proj,onto,_⟩ := atom
  obtain ⟨a,ax⟩ := onto A ha
  obtain ⟨b,by'⟩ := onto B hb
  have fa := ((hp.atPair h a A).mp ax).2.1
  have fb := ((hp.atPair h b B).mp by').2.1
  apply (match_eq h hu.1 family hq hp ax by').mpr
  by_contra diff
  obtain ⟨k,hk,div⟩ := distinguish h hu (maps _ fa) (maps _ fb) tr ext diff
  obtain ⟨D,kd,_⟩ := proj k hk
  have eq := cols D ((hp.atPair h k D).mp kd).1
  rw [reads.2 k a D A kd ax,reads.2 k b D B kd by',← bin_event h hu.1,
    ← bin_event h hu.1] at eq
  have same : Large s U (fun i => HoldsAt s R k a i ↔ HoldsAt s R k b i) := by
    apply large_iff_of_iff hu _ _ eq <;> separate_fo h
  have absurdity : Large s U (fun _ => False) := by
    apply Large.combine hu.1 div same
    rintro i hi ⟨x,kx,y,z,ay,bz,n⟩ e
    apply n
    constructor
    · intro r
      obtain ⟨x',z',kx',bz',q⟩ := e.mp ⟨x,y,kx,ay,r⟩
      obtain rfl := (family k hk).2 _ _ _ hi kx kx'
      obtain rfl := (family b fb).2 _ _ _ hi bz bz'
      exact q
    · intro r
      obtain ⟨x',y',kx',ay',q⟩ := e.mpr ⟨x,z,kx,bz,r⟩
      obtain rfl := (family k hk).2 _ _ _ hi kx kx'
      obtain rfl := (family a fa).2 _ _ _ hi ay ay'
      exact q
  obtain ⟨Z,hZ,z⟩ := absurdity
  obtain ⟨i,hi⟩ := hu.1.2.2.1 _ hZ
  exact z i hi

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
def extSentence : Sentence ExtTransfer := by reify_fo
theorem ext_closed : extSentence.form.Closed := by check_fo_closed
def ExtensionalityTransfer := purify extSentence.form
theorem ext_pure_closed : PureForm ExtensionalityTransfer ∧ ExtensionalityTransfer.Closed :=
  ⟨purify_pure _,purify_closed ext_closed⟩

theorem pure_ext : Proves PureZFC ExtensionalityTransfer := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (extSentence.correct r v).mpr (ext_transfer h)
end ZF.Product
