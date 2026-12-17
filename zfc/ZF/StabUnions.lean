import ZF.StabPower
import ZF.StabVisible

/-! Lower bounds on the number of orbits with no lower restriction
on the successor rank. A union of predecessor orbits is fixed by every
group element, so unequal unions give distinct singleton orbits. -/
namespace ZF.Stab
open Stage Tower Orbit
variable {M : Type} {s : Str M} {G X B Y C S D E P Q V W K T : M}

lemma union_point (h : Models s) (nx : Next s G S X B Y C)
    (ns : ∃ F, s.mem F S) (dx : Partition s G X B D) (pd : Sub s P D)
    (ex : Expand s X s.zero P V) :
    s.mem V Y ∧ ∀ g, s.mem g G → act s C g V V := by
  have car (g) (hg : s.mem g G) : Carries s X B g V V :=
    expand_fixed dx pd ex hg (fun _ _ _ _ _ => iff_of_false (h.empty _) (h.empty _))
  obtain ⟨F,hf⟩ := ns
  have vy := (nx.1 _).mpr ⟨fun _ e => ((ex _).mp e).1,F,hf,fun g hg _ => car g hg⟩
  exact ⟨vy,fun g hg => (transfer h nx.2 hg vy vy).mpr (car g hg)⟩

lemma recover_union (h : Models s) (laws : Synchronous s G X B Y C)
    (ng : ∃ g, s.mem g G) (cd : Classes s G X B D) (pd : Sub s P D) (qd : Sub s Q D)
    (ex : Expand s X s.zero P V) (ey : Expand s X s.zero Q V) : P = Q := by
  have dx := partition h laws ng cd
  have readback (U A) (ud : s.mem U D) (ad : Sub s A D)
      (ea : Expand s X s.zero A V) : s.mem U A ↔ ∃ x, s.mem x U ∧ s.mem x V := by
    constructor
    · intro ua
      obtain ⟨x,hx,cl⟩ := (cd _).mp ud
      have xu := (cl _).mpr ⟨hx,fix laws ng hx⟩
      exact ⟨x,xu,(ea _).mpr ⟨hx,.inr ⟨U,ua,xu⟩⟩⟩
    · rintro ⟨x,xu,xv⟩
      obtain ⟨Z,za,xz⟩ := ((ea _).mp xv).2.resolve_left (h.empty _)
      obtain ⟨g,hg,xx⟩ := dx.2.2.1 _ _ _ ud xu xu
      obtain rfl := dx.2.2.2 _ _ _ _ _ ud (ad _ za) xu xz hg xx
      exact za
  exact h.ext fun U => ⟨fun up => (readback U Q (pd U up) qd ey).mpr
      ((readback U P (pd U up) pd ex).mp up),
    fun uq => (readback U P (qd U uq) pd ex).mpr ((readback U Q (qd U uq) qd ey).mp uq)⟩

theorem union_lower (h : Models s) (laws : Synchronous s G X B Y C)
    (ng : ∃ g, s.mem g G) (ns : ∃ F, s.mem F S) (nx : Next s G S X B Y C)
    (cd : Classes s G X B D) (ce : Classes s G Y C E) (pow : Pow s D T) : Embeds s T E := by
  have dx := partition h laws ng cd
  have dy := partition h laws.flip ng ce
  obtain ⟨R,hr⟩ := TreeRec.pairBox h T E
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z R ∧
    ∃ P U V, z = s.pair P U ∧ s.mem V U ∧ Expand s X s.zero P V := by separate_fo h
  apply tags_embed h (f := f)
  · intro P pt
    obtain ⟨V,ev⟩ : ∃ V, Expand s X s.zero P V := by unfold Expand; separate_fo h
    have vy := (union_point h nx ns dx ((pow _).mp pt) ev).1
    obtain ⟨U,ue,vu⟩ := dy.2.1 V vy
    exact ⟨U,ue,(hf _).mpr ⟨hr _ _ pt ue,P,U,V,rfl,vu,ev⟩⟩
  · intro P Q U pt qt ue pu qu
    obtain ⟨_,_,_,V,e,vu,ev⟩ := (hf _).mp pu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨_,_,_,W,e,wu,ew⟩ := (hf _).mp qu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨g,hg,vw⟩ := dy.2.2.1 _ _ _ ue vu wu
    obtain ⟨vy,fv⟩ := union_point h nx ns dx ((pow _).mp pt) ev
    obtain rfl := (laws.1 _ hg).2.2.2.1 _ _ _ vy (dy.1 _ ue _ wu) vy vw (fv _ hg)
    exact recover_union h laws ng cd ((pow _).mp pt) ((pow _).mp qt) ev ew

theorem union_step {N L C' D' J W' E' A U f n m : M}
    (h : Models s) (b : Ray.Built s N L C' D' J W' E')
    (ag : Ray.Automorphisms s W' E' G A) (ss : Supports s G W' A S)
    (t : Ray.Tail s W' U) (sf : Sequence s G S U A f)
    (nn : Num s n) (sm : Succ s n m) (vx : value s f n X B) (vy : value s f m Y C)
    (cd : Classes s G X B D) (ce : Classes s G Y C E)
    (kd : Embeds s K D) (pow : Pow s K P) : Embeds s P E := by
  have iv := t.inv h b ag
  have rx : OnRank s G W' A S X B := ⟨U,f,n,iv,sf,nn,vx⟩
  have ry : OnRank s G W' A S Y C := ⟨U,f,m,iv,sf,succNum h nn sm,vy⟩
  obtain ⟨F,hf⟩ := stabilizer h G A s.zero
  have fs := (ss _).mpr ⟨s.zero,fin0 h W',hf⟩
  obtain ⟨T,ht⟩ := h.power D
  exact embeds_trans h (power_embed h kd pow (T := T) ht)
    (union_lower h (Orbit.simultaneous h ag rx ry) (identity_member h ag)
      ⟨F,fs⟩ (succession h sf.1 nn sm vx vy) cd ce ht)

end ZF.Stab
