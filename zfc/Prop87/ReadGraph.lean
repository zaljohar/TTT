import Prop87.Sets

/-!
# Identification with the graph used by the first-order proof

Use exactly the transitivity and fullness assumptions of BethCalibration.
In particular we do not read the power sets in a nonstandard model as
external power sets. No satisfaction assumption about ZFC is needed.
-/
noncomputable section
namespace ZF.TypeCardinal
open BethCalibration BethCardinal ZFSet Stage Ordinal
variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}
variable {A B C D F I J S W E X Y : M}

theorem num_lt {m n : ℕ} : num m ∈ num n ↔ m < n :=
  toZFSet_mem_toZFSet_iff.trans Nat.cast_lt

theorem below_num {x : ZFSet.{0}} {n : ℕ} (h : x ∈ num n) :
    ∃ k : ℕ, k < n ∧ x = num k := by
  obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp h
  obtain ⟨k,rfl⟩ := lt_omega0.mp (ha.trans (natCast_lt_omega0 _))
  exact ⟨k,Nat.cast_lt.mp ha,rfl⟩

variable (r : Realizes s e)
include r

theorem reads_large {n : ℕ} (ei : e I = num n) : Ray.Large s I ↔ 2 ≤ n := by
  constructor
  · rintro ⟨j,k,hj,hk⟩
    obtain ⟨a,ha,ea⟩ := below_num (ei ▸ r.mem.mp hk : e k ∈ num n)
    obtain ⟨b,hb,_⟩ := below_num (ea ▸ r.mem.mp hj : e j ∈ num a)
    omega
  · intro hn
    obtain ⟨j,ej⟩ := r.nat_image 0
    obtain ⟨k,ek⟩ := r.nat_image 1
    exact ⟨j,k,r.mem.mpr (by rw [ej,ek,num_lt]; exact Nat.zero_lt_one),
      r.mem.mpr (by rw [ek,ei,num_lt]; exact hn)⟩

/-- Express an internal membership specification by an external set.
The right side of the equivalence includes representability of each element. -/
theorem reads_spec {P : M → Prop} {Z : ZFSet.{0}}
    (hz : ∀ z, z ∈ Z ↔ ∃ a, e a = z ∧ P a) :
    (∀ a, s.mem a X ↔ P a) ↔ e X = Z := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [hz]
    constructor
    · intro hm
      obtain ⟨a,rfl⟩ := r.down hm
      exact ⟨a,rfl,(h a).mp (r.mem.mpr hm)⟩
    · rintro ⟨a,rfl,ha⟩
      exact r.mem.mp ((h a).mpr ha)
  · intro h a
    rw [r.mem,h,hz]
    exact ⟨fun ⟨b,hb,p⟩ => r.inj hb ▸ p,fun p => ⟨a,rfl,p⟩⟩

theorem reads_palette (hn : Ray.Omega s A) (it : Iterates s A (Ray.PowerStep s) B) :
    Ray.Palette s A B C ↔ e C = palette := by
  have en : e A = N := r.omega_iff.mp hn
  apply reads_spec r
  intro z
  rw [palette,mem_union,ZFSet.mem_iUnion]
  constructor
  · rintro (hb|⟨n,he⟩)
    · obtain ⟨_,ht,p,hp,rfl⟩ := mem_prod.mp hb
      obtain rfl := mem_singleton.mp ht
      obtain ⟨i,hi,k,hk,rfl⟩ := mem_prod.mp hp
      rw [← en] at hi hk
      obtain ⟨a,rfl⟩ := r.down hi
      obtain ⟨b,rfl⟩ := r.down hk
      exact ⟨Ray.Base s a b,by rw [Ray.Base,r.pair,r.pair,r.zero],
        .inl ⟨a,b,r.mem.mpr hi,r.mem.mpr hk,rfl⟩⟩
    · obtain ⟨_,ht,p,hp,rfl⟩ := mem_prod.mp he
      obtain rfl := mem_singleton.mp ht
      obtain ⟨_,hi,y,hy,rfl⟩ := mem_prod.mp hp
      obtain rfl := mem_singleton.mp hi
      obtain ⟨i,ei⟩ := r.nat_image (n+2)
      have ni := r.standard_num.mpr ⟨_,ei⟩
      obtain ⟨T,hT⟩ := it.2.1 i ni
      have g := (hT T).mpr rfl
      rw [← en,← (r.reads_stage it ei).mp g] at hy
      obtain ⟨u,rfl⟩ := r.down hy
      refine ⟨Ray.Extra s i u,by simp only [Ray.Extra,r.pair,r.zero,ei],
        .inr ⟨i,T,u,(hn i).mpr ni,(reads_large r ei).mpr ?_,g,r.mem.mpr hy,rfl⟩⟩
      omega
  · rintro ⟨_,rfl,(⟨i,k,hi,hk,rfl⟩|⟨i,T,u,hi,hl,g,hu,rfl⟩)⟩
    · left
      rw [Ray.Base,r.pair,r.pair,r.zero]
      apply pair_mem_prod.mpr
      rw [mem_singleton,pair_mem_prod,← en]
      exact ⟨rfl,r.mem.mp hi,r.mem.mp hk⟩
    · obtain ⟨m,ei⟩ := r.standard_num.mp ((hn i).mp hi)
      have hm := (reads_large r ei).mp hl
      obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
      right
      refine ⟨n,?_⟩
      simp only [extra,Ray.Extra,r.pair,r.zero,pair_mem_prod,mem_singleton,ei,
        ← en,← (r.reads_stage it ei).mp g]
      exact ⟨trivial,trivial,r.mem.mp hu⟩

theorem reads_points {t : ℕ} (ec : e C = palette) (ei : e I = num t)
    (ed : e D = address t) (z : ZFSet.{0}) :
    z ∈ slice t ↔ ∃ x, e x = z ∧ Ray.Slice s C I D x := by
  rw [slice,points,← ec,← ei,← ed]
  constructor
  · intro hz
    obtain ⟨_,ht,p,hp,rfl⟩ := mem_prod.mp hz
    obtain rfl := mem_singleton.mp ht
    obtain ⟨c,hc,q,hq,rfl⟩ := mem_prod.mp hp
    obtain ⟨b,hb,U,hU,rfl⟩ := mem_prod.mp hq
    obtain ⟨a,rfl⟩ := r.down hc
    obtain ⟨d,rfl⟩ := r.down hb
    obtain ⟨u,rfl⟩ := r.full (mem_powerset.mp hU)
    exact ⟨Ray.Point s I a d u,by simp only [Ray.Point,r.pair],
      a,d,u,r.mem.mpr hc,r.mem.mpr hb,r.sub_iff.mpr (mem_powerset.mp hU),rfl⟩
  · rintro ⟨_,rfl,c,b,u,hc,hb,hu,rfl⟩
    simp only [Ray.Point,r.pair,pair_mem_prod,mem_singleton,mem_powerset]
    exact ⟨trivial,r.mem.mp hc,r.mem.mp hb,r.sub_iff.mp hu⟩

theorem reads_step {t : ℕ} (ec : e C = palette) (ei : e I = num t)
    (ed : e D = address t) :
    Ray.AddressStep s C I D Y ↔ e Y = address (t+1) := by
  apply reads_spec r
  intro z
  change z ∈ address t ∪ slice t ↔ _
  rw [mem_union,← ed,reads_points r ec ei ed]
  constructor
  · rintro (h|⟨a,rfl,ha⟩)
    · obtain ⟨a,rfl⟩ := r.down h
      exact ⟨a,rfl,.inl (r.mem.mpr h)⟩
    · exact ⟨a,rfl,.inr ha⟩
  · rintro ⟨a,rfl,h|h⟩
    · exact .inl (r.mem.mp h)
    · exact .inr ⟨a,rfl,h⟩

theorem reads_address (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F) {t : ℕ} (ei : e I = num t) :
    Graph s F I D ↔ e D = address t := by
  induction t generalizing I D with
  | zero =>
    have h := r.inj (ei.trans (num_zero.trans r.zero.symm))
    rw [h,it.2.2.1,address,← en,r.inj.eq_iff]
  | succ t ih =>
    obtain ⟨j,ej⟩ := r.nat_image t
    have nj := r.standard_num.mpr ⟨t,ej⟩
    have sj : Succ s j I := r.succ.mpr (by rw [ei,ej,num_next])
    obtain ⟨U,hu⟩ := Ray.getAddr it nj
    rw [it.2.2.2 _ _ _ _ nj sj hu]
    exact reads_step r ec ej ((ih ej).mp hu)

theorem reads_time (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F) {t : ℕ} (ei : e I = num t)
    (z : ZFSet.{0}) :
    z ∈ slice t ↔ ∃ x, e x = z ∧ Ray.AtTime s C F I x := by
  have ni := r.standard_num.mpr ⟨t,ei⟩
  obtain ⟨D,hd⟩ := Ray.getAddr it ni
  rw [reads_points r ec ei ((reads_address r en ec it ei).mp hd)]
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨x,hx,D,hd,p⟩
  · rintro ⟨x,hx,Y,hy,p⟩
    exact ⟨x,hx,Ray.uniqueAddr it ni hy hd ▸ p⟩

theorem reads_vertices (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F) :
    Ray.Vertices s A C F W ↔ e W = carrier := by
  apply reads_spec r
  intro z
  rw [carrier,ZFSet.mem_iUnion]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,ei⟩ := r.nat_image t
    obtain ⟨x,hx,p⟩ := (reads_time r en ec it ei z).mp ht
    exact ⟨x,hx,i,r.mem.mpr (by rw [ei,en]; exact num_mem _),p⟩
  · rintro ⟨x,hx,i,hi,p⟩
    obtain ⟨t,ei⟩ := omega_cases (en ▸ r.mem.mp hi : e i ∈ N)
    exact ⟨t,(reads_time r en ec it ei z).mpr ⟨x,hx,p⟩⟩

theorem reads_slice_graph (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F) (hs : Ray.SliceGraph s A C F S)
    {t : ℕ} (ei : e I = num t) : Graph s S I X ↔ e X = slice t := by
  constructor
  · intro gx
    obtain ⟨j,_,Y,eq,p⟩ := (hs _).mp gx
    have eq' := congrArg e eq
    rw [r.pair,r.pair,pair_inj,r.inj.eq_iff,r.inj.eq_iff] at eq'
    obtain ⟨rfl,rfl⟩ := eq'
    exact (reads_spec r (reads_time r en ec it ei)).mp p
  · intro ex
    exact (hs _).mpr ⟨I,r.mem.mpr (by rw [ei,en]; exact num_mem _),X,rfl,
      (reads_spec r (reads_time r en ec it ei)).mpr ex⟩

/-- Identification for every realization of the *existing* graph predicate,
including the slice actually stored at each finite time. -/
theorem reads_built (b : Ray.Built s A B C F S W E) :
    e C = palette ∧ (∀ t : ℕ, ∀ i X, e i = num t → (Graph s S i X ↔ e X = slice t)) ∧
    e W = carrier := by
  have en := r.omega_iff.mp b.omega
  have ec := (reads_palette r b.omega b.powers).mp b.palette
  exact ⟨ec,fun _ _ _ ei => reads_slice_graph r en ec b.addresses b.slices ei,
    (reads_vertices r en ec b.addresses).mp b.vertices⟩

end ZF.TypeCardinal
