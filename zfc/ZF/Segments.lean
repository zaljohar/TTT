import ZF.RankOrder

/-!
# Initial segments of the internal ranks
The direct construction only has to supply coordinates on each finite
segment separately. Its sets of coordinates may vary with the segment.
-/
namespace ZF.Code.Ranks
open Stage Support
variable {M : Type} (s : Str M)

def Initial (f n J : M) :=
  ∀ k, s.mem k J ↔ ∃ i, s.mem i n ∧ Graph s f i k

def Segments (f I : M) :=
  ∀ J, s.mem J I ↔ ∃ n, Num s n ∧ Initial s f n J

variable {s} {f b H n i j x y : M}

theorem segment (h : Models s) (sy : Syntax s (store s b) H) (iso : Iso s b f)
    (nn : Num s n) : ∃ J, Initial s f n J := by
  obtain ⟨J,hJ⟩ : ∃ J, ∀ z, s.mem z J ↔ s.mem z H ∧
    ∃ i, s.mem i n ∧ Graph s f i z := by separate_fo h
  refine ⟨J,fun k => (hJ k).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨i,hi,hk⟩ := e
  exact sy.2.2.2.2.1 _ (iso.2.1 i k (Ray.numLt h nn hi) hk)

theorem segments (h : Models s) (sy : Syntax s (store s b) H) (iso : Iso s b f) :
    ∃ I, Segments s f I ∧ Cover s b I := by
  obtain ⟨P,hP⟩ := h.power H
  obtain ⟨I,hI⟩ : ∃ I, ∀ J, s.mem J I ↔ s.mem J P ∧
    ∃ n, Num s n ∧ Initial s f n J := by separate_fo h
  have seg : Segments s f I := by
    intro J
    refine (hI J).trans ⟨And.right,fun e => ⟨(hP _).mpr ?_,e⟩⟩
    obtain ⟨n,nn,hj⟩ := e
    intro k hk
    obtain ⟨i,hi,ik⟩ := (hj k).mp hk
    exact sy.2.2.2.2.1 _ (iso.2.1 i k (Ray.numLt h nn hi) ik)
  refine ⟨I,seg,?_,?_⟩
  · intro k nk
    obtain ⟨i,ni,ik⟩ := iso.2.2.1 k nk
    obtain ⟨j,sj⟩ := h.adjoin i i
    have nj := succNum h ni sj
    obtain ⟨J,hJ⟩ := segment h sy iso nj
    exact ⟨J,(seg J).mpr ⟨j,nj,hJ⟩,(hJ k).mpr ⟨i,succMem sj,ik⟩⟩
  · intro X Y hx hy
    obtain ⟨m,nm,mx⟩ := (seg X).mp hx
    obtain ⟨n,nn,ny⟩ := (seg Y).mp hy
    rcases comparable h nm nn with hmn|hnm
    · refine ⟨Y,hy,?_,fun _ e => e⟩
      intro k hk
      obtain ⟨i,hi,ik⟩ := (mx k).mp hk
      exact (ny k).mpr ⟨i,strip (numGood h nn).1 hmn hi,ik⟩
    · refine ⟨X,hx,fun _ e => e,?_⟩
      intro k hk
      obtain ⟨i,hi,ik⟩ := (ny k).mp hk
      exact (mx k).mpr ⟨i,(numGood h nm).1 n i hnm hi,ik⟩

end ZF.Code.Ranks
