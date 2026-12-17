import ZF.CardPairNat

/-! Pairing is preserved by taking the full internal power set. The
pairing relation for the previous level need not be single-valued, because
the two coordinates can be read off at any of their tagged images. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def Merge (K p a b X Y Z : M) :=
  ∀ i z, s.mem i K → s.mem z K →
    (act s p a i z → (s.mem z Z ↔ s.mem i X)) ∧
    (act s p b i z → (s.mem z Z ↔ s.mem i Y))

variable {s} {N L C D J W E K P p a b X Y Z i : M}

theorem merge (h : Models s) (pm : PairingMap s K p) (ha : s.mem a K) (hb : s.mem b K)
    (ne : a ≠ b) (sx : Sub s X K) (sy : Sub s Y K) :
    ∃ Z, Sub s Z K ∧ Merge s K p a b X Y Z := by
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ z, s.mem z Z ↔ s.mem z K ∧
      ((∃ i, s.mem i X ∧ act s p a i z) ∨ (∃ i, s.mem i Y ∧ act s p b i z)) := by separate_fo h
  refine ⟨Z,fun _ e => ((hZ _).mp e).1,fun i z hi hz => ⟨?_,?_⟩⟩
  · intro ai
    refine ⟨?_,fun ix => (hZ _).mpr ⟨hz,.inl ⟨i,ix,ai⟩⟩⟩
    intro e
    rcases ((hZ _).mp e).2 with ⟨j,jx,aj⟩|⟨j,jy,bj⟩
    · exact (pm.2 _ _ _ _ _ ha (sx _ jx) ha hi hz aj ai).2 ▸ jx
    · exact (ne (pm.2 _ _ _ _ _ ha hi hb (sy _ jy) hz ai bj).1).elim
  · intro bi
    refine ⟨?_,fun iy => (hZ _).mpr ⟨hz,.inr ⟨i,iy,bi⟩⟩⟩
    intro e
    rcases ((hZ _).mp e).2 with ⟨j,jx,aj⟩|⟨j,jy,bj⟩
    · exact (ne (pm.2 _ _ _ _ _ ha (sx _ jx) hb hi hz aj bi).1).elim
    · exact (pm.2 _ _ _ _ _ hb (sy _ jy) hb hi hz bj bi).2 ▸ jy

theorem read_tag (h : Models s) (pm : PairingMap s K p) (ha : s.mem a K)
    (sx : Sub s X K) (sy : Sub s Y K)
    (same : ∀ i z, s.mem i K → s.mem z K → act s p a i z → (s.mem i X ↔ s.mem i Y)) :
    X = Y := by
  apply h.ext
  intro i
  by_cases hi : s.mem i K
  · obtain ⟨z,hz,az⟩ := pm.1 _ _ ha hi
    exact same _ _ hi hz az
  · exact ⟨fun e => (hi (sx _ e)).elim,fun e => (hi (sy _ e)).elim⟩

theorem pairable_power (h : Models s) (pk : Pairable s K) (pow : Ray.PowerStep s i K P) :
    Pairable s P := by
  obtain ⟨⟨a,b,ha,hb,ne⟩,p,pm⟩ := pk
  obtain ⟨B,hB⟩ := TreeRec.pairBox h P P
  obtain ⟨T,hT⟩ := TreeRec.pairBox h P B
  obtain ⟨q,hq⟩ : ∃ q, ∀ w, s.mem w q ↔ s.mem w T ∧
      ∃ X Y Z, w = s.pair X (s.pair Y Z) ∧ Merge s K p a b X Y Z := by separate_fo h
  refine ⟨⟨s.zero,K,(pow _).mpr (fun _ e => (h.empty _ e).elim),
    (pow _).mpr (fun _ => id),by intro e; subst K; exact h.empty _ ha⟩,q,?_,?_⟩
  · intro X Y hx hy
    obtain ⟨Z,sz,m⟩ := merge h pm ha hb ne ((pow _).mp hx) ((pow _).mp hy)
    have hz := (pow _).mpr sz
    exact ⟨Z,hz,(hq _).mpr ⟨hT _ _ hx (hB _ _ hy hz),X,Y,Z,rfl,m⟩⟩
  · have read (X Y Z) (e : act s q X Y Z) : Merge s K p a b X Y Z := by
      obtain ⟨_,A,C,D,eq,m⟩ := (hq _).mp e
      obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
      exact m
    intro X Y U V Z hx hy hu hv _ e e'
    have l := read _ _ _ e
    have r := read _ _ _ e'
    exact ⟨read_tag h pm ha ((pow _).mp hx) ((pow _).mp hu)
      (fun _ _ hi hz ai => ((l _ _ hi hz).1 ai).symm.trans ((r _ _ hi hz).1 ai)),
      read_tag h pm hb ((pow _).mp hy) ((pow _).mp hv)
      (fun _ _ hi hz bi => ((l _ _ hi hz).2 bi).symm.trans ((r _ _ hi hz).2 bi))⟩

theorem pairable_beth (h : Models s) (b : Ray.Built s N L C D J W E)
    (n K : M) (nn : Num s n) (nk : Graph s L n K) : Pairable s K := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧
      ∀ X, Graph s L i X → Pairable s X := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(b.omega _).mpr (numZero s),?_⟩,?_⟩
    · intro X hx
      obtain rfl := (b.powers.2.2.1 _).mp hx
      exact NumPair.build h b.omega
    intro i hi
    obtain ⟨ni,ih⟩ := (hA _).mp hi
    have numi := (b.omega _).mp ni
    obtain ⟨j,sj⟩ := h.adjoin i i
    refine ⟨j,(hA _).mpr ⟨(b.omega _).mpr (succNum h numi sj),?_⟩,sj⟩
    intro Y ey
    obtain ⟨X,hx⟩ := b.powers.2.1 _ numi
    have ex := (hx _).mpr rfl
    exact pairable_power h (ih _ ex) ((b.powers.2.2.2 _ _ _ _ numi sj ex).mp ey)
  exact ((hA _).mp (nn A ind)).2 _ nk

end ZF.Orbit
