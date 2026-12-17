import ZF.CountVertices

/-! The full rank is bounded by W whenever the power of the previous
orbit bound fits in W. The cover is indexed by the actual internal
finite subsets, which inject into W by the address construction. -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} (s : Str M)

def SupportedPart (G Z B F T : M) := ∀ z, s.mem z T ↔ s.mem z Z ∧ Holds s G B z F

variable {s} {N L C D J W E G A S X Y B Z B' K P H U O n j f : M}

theorem support_cover (h : Models s) (b : Built s N L C D J W E)
    (loc : Local s G W U Z B')
    (sl : ∀ F T, Tower.Fin s W F → SupportedPart s G Z B' F T → Embeds s T W) :
    Embeds s Z W := by
  obtain ⟨Q,hq⟩ := h.power Z
  obtain ⟨D',hd⟩ : ∃ D', ∀ T, s.mem T D' ↔ s.mem T Q ∧
    ∃ F, Tower.Fin s W F ∧ SupportedPart s G Z B' F T := by separate_fo h
  apply coverBound (D := D') h (vertex_pair h b)
  · exact fun T ht => (hq _).mp ((hd _).mp ht).1
  · intro z hz
    obtain ⟨F,ff,_,fz⟩ := loc _ hz
    obtain ⟨T,ht⟩ : ∃ T, SupportedPart s G Z B' F T := by unfold SupportedPart; separate_fo h
    exact ⟨T,(hd _).mpr ⟨(hq _).mpr (fun _ e => ((ht _).mp e).1),F,ff,ht⟩,(ht _).mpr ⟨hz,fz⟩⟩
  · obtain ⟨R,hr⟩ := TreeRec.pairBox h D' W
    obtain ⟨r,hg⟩ : ∃ r, ∀ t, s.mem t r ↔ s.mem t R ∧
      ∃ T F i, t = s.pair T (Point s i (Base s s.zero s.zero) s.zero F) ∧
        SupportedPart s G Z B' F T := by separate_fo h
    apply tags_embed (f := r) h
    · intro T ht
      obtain ⟨_,F,ff,p⟩ := (hd _).mp ht
      obtain ⟨i,iw⟩ := encode_support h b ff
      exact ⟨_,iw,(hg _).mpr ⟨hr _ _ ht iw,T,F,i,rfl,p⟩⟩
    · intro T T' z _ _ _ tz tz'
      obtain ⟨_,_,F,i,e,pp⟩ := (hg _).mp tz
      obtain ⟨_,_,F',k,e',qq⟩ := (hg _).mp tz'
      obtain ⟨rfl,ei⟩ := h.pair_inj.mp e
      obtain ⟨rfl,ek⟩ := h.pair_inj.mp e'
      obtain rfl := ((point_inj h).mp (ei.symm.trans ek)).2.2.2
      exact h.ext fun z => (pp z).trans (qq z).symm
  · intro T ht
    obtain ⟨_,F,ff,p⟩ := (hd _).mp ht
    exact sl _ _ ff p

theorem support_upper (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (sj : Succ s n j)
    (vx : Tower.value s f n Y B) (vy : Tower.value s f j Z B')
    (cl : Classes s G Y B O) (pk : Pairable s K)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) (em : Embeds s O K)
    {F T : M} (ff : Tower.Fin s W F) (part : SupportedPart s G Z B' F T) : Embeds s T P := by
  obtain ⟨U,hu⟩ := a.2.1 _ nn
  have loc := localize h b ag ss t sf a nn ((hu _).mpr rfl) vx
  have ry : OnRank s G W A S Y B := ⟨X,f,n,t.inv h b ag,sf,nn,vx⟩
  obtain ⟨r,tr⟩ := suborbitTags h b ag ry (agreeing h ag t sf nn vx) loc ff pk cl em
  exact fixed_bound h (Tower.succession h sf.1 nn sj vx vy) tr pw
    (fun _ he => ((part _).mp he).1) (fun _ he => ((part _).mp he).2)

theorem carrier_upper (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (sj : Succ s n j)
    (vx : Tower.value s f n Y B) (vy : Tower.value s f j Z B')
    (cl : Classes s G Y B O) (pk : Pairable s K)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) (em : Embeds s O K)
    (ew : Embeds s P W) : Embeds s Z W := by
  have nj := succNum h nn sj
  obtain ⟨U,hu⟩ := a.2.1 _ nj
  apply support_cover h b (localize h b ag ss t sf a nj ((hu _).mpr rfl) vy)
  exact fun _ _ ff part =>
    embeds_trans h (support_upper h b ag ss t sf a nn sj vx vy cl pk pw em ff part) ew
end ZF.Orbit
