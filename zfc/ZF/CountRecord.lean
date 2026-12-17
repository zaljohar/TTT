import ZF.GraphFiniteLaws

/-! The two arrays of incidences of a moved finite support with a fixed
finite support. Equality of both records is enough to extend a diagram. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def SameRecord (E F T g j : M) :=
  ∀ x y u v, s.mem x T → s.mem y F → Graph s g x u → Graph s j x v →
    ((u = y ↔ v = y) ∧ (Edge s E u y ↔ Edge s E v y))

def Patch (F T g j a b : M) :=
  (s.mem a F ∧ a = b) ∨ (∃ x, s.mem x T ∧ Graph s g x a ∧ Graph s j x b)

variable {s}

theorem match_record (h : Models s) {W E G A F T g j : M}
    (ag : Automorphisms s W E G A) (ext : FinExtend s W E G)
    (sym : ∀ x y, Edge s E x y → Edge s E y x)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T)
    (hg : s.mem g G) (hj : s.mem j G) (rec : SameRecord s E F T g j) :
    ∃ k, s.mem k G ∧ (∀ x, s.mem x F → Graph s k x x) ∧
    ∀ x u v, s.mem x T → Graph s g x u → Graph s j x v → Graph s k u v := by
  have ga := (ag.1 _).mp hg
  have ja := (ag.1 _).mp hj
  have wr (a b) (ab : Patch s F T g j a b) :
      s.mem a W ∧ s.mem b W ∧ ∀ c, Col s a c ↔ Col s b c := by
    rcases ab with ⟨ha,rfl⟩|⟨x,_,gx,jx⟩
    · exact ⟨ff.1 _ ha,ff.1 _ ha,fun _ => Iff.rfl⟩
    · have e := ga.entry h gx
      have e' := ja.entry h jx
      exact ⟨e.2.1,e'.2.1,fun c => (e.2.2 c).symm.trans (e'.2.2 c)⟩
  obtain ⟨Z,hz⟩ := TreeRec.pairBox h W W
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t Z ∧
      ∃ a b, t = s.pair a b ∧ Patch s F T g j a b := by separate_fo h
  have read (a b) : Graph s p a b ↔ Patch s F T g j a b := by
    refine (hp _).trans ⟨?_,fun e => ⟨hz a b (wr _ _ e).1 (wr _ _ e).2.1,a,b,rfl,e⟩⟩
    rintro ⟨_,x,y,eq,e⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact e
  have haf : FinPartial s W E p := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      obtain ⟨_,a,b,rfl,e⟩ := (hp _).mp ht
      exact ⟨a,b,rfl,wr _ _ e⟩
    · intro a b u v ab uv
      rcases (read _ _).mp ab with ⟨ha,rfl⟩|⟨x,hx,gx,jx⟩ <;>
        rcases (read _ _).mp uv with ⟨hu,rfl⟩|⟨y,hy,gy,jy⟩
      · exact ⟨Iff.rfl,Iff.rfl⟩
      · obtain ⟨eq,e⟩ := rec y a _ _ hy ha gy jy
        exact ⟨eq_comm.trans (eq.trans eq_comm),
          ⟨fun he => sym _ _ (e.mp (sym _ _ he)),fun he => sym _ _ (e.mpr (sym _ _ he))⟩⟩
      · exact rec x u _ _ hx hu gx jx
      · obtain ⟨eq,e⟩ := ga.2.2.2 _ _ _ _ gx gy
        obtain ⟨eq',e'⟩ := ja.2.2.2 _ _ _ _ jx jy
        exact ⟨eq.symm.trans eq',e.symm.trans e'⟩
    · obtain ⟨B,hb,gb⟩ := Tower.finImage h ((ag.permutations h).1 _ hg) ft
      obtain ⟨C,hc,jc⟩ := Tower.finImage h ((ag.permutations h).1 _ hj) ft
      obtain ⟨D,hd,bd,cd⟩ := Tower.finUnion h hb hc
      obtain ⟨U,hu,fu,du⟩ := Tower.finUnion h ff hd
      refine ⟨U,hu,fun a b ab => ?_⟩
      rcases (read _ _).mp ab with ⟨ha,rfl⟩|⟨x,hx,gx,jx⟩
      · exact ⟨fu _ ha,fu _ ha⟩
      · exact ⟨du _ (bd _ (gb x a hx (ga.entry h gx).2.1 ((ag.2 _ _ _).mpr ⟨hg,gx⟩))),
          du _ (cd _ (jc x b hx (ja.entry h jx).2.1 ((ag.2 _ _ _).mpr ⟨hj,jx⟩)))⟩
  obtain ⟨k,hk,pk⟩ := ext _ haf
  exact ⟨k,hk,fun x hx => pk _ ((read _ _).mpr (.inl ⟨hx,rfl⟩)),
    fun x u v hx gx jx => pk _ ((read _ _).mpr (.inr ⟨x,hx,gx,jx⟩))⟩
end ZF.Ray
