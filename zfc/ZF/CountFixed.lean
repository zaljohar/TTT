import ZF.CountTag
import ZF.RadiusLocal

/-! A supported subset is determined by the tags attained by its members.
The tags identify elements only along orbits of the pointwise stabilizer.
Choice is used inside the model to select the tag maps simultaneously. -/
namespace ZF.Orbit
open Tower Stage Ray
variable {M : Type} (s : Str M)

def FixRelation (G B F x y : M) := ∃ k, s.mem k G ∧ Fixes s k F ∧ act s B k x y

def SuborbitTags (G X B F K f : M) := Tags s X K f ∧
  ∀ x y z, s.mem x X → s.mem y X → s.mem z K → Graph s f x z → Graph s f y z →
    FixRelation s G B F x y

def Trace (K f U z : M) := ∀ a, s.mem a z ↔ s.mem a K ∧ ∃ x, s.mem x U ∧ Graph s f x a

variable {s} {N L C D J W E G A S X Y B Z H K P F T U f x y : M}

theorem orbit_agree (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (iv : Inherited s G W A X B)
    (ea : Agreeing s G W X B) (ff : Tower.Fin s W F) (ft : Tower.Fin s W T)
    {a g j : M} (ha : s.mem a X) (at' : Holds s G B a T) (hg : s.mem g G) (hj : s.mem j G)
    (hx : s.mem x X) (hy : s.mem y X) (ax : act s B g a x) (ay : act s B j a y)
    (eq : SameRecord s E F T g j) : FixRelation s G B F x y := by
  obtain ⟨k,hk,fk,mt⟩ := match_record h ag (finiteExtension h b ag)
    (fun _ _ => edge_symm h b.edges) ff ft hg hj eq
  obtain ⟨l,al,hl⟩ := ((ag.1 _).mp hg).compose h ((ag.1 _).mp hk)
  have lg := (ag.1 _).mpr al
  have mul : Tower.Product s W A g k l := by
    intro u v w _ _ _ gu kv
    exact (ag.2 _ _ _).mpr ⟨lg,(hl _ _).mpr ⟨v,((ag.2 _ _ _).mp gu).2,((ag.2 _ _ _).mp kv).2⟩⟩
  obtain ⟨z,hz,kz⟩ := (iv.1 _ hk).1 _ hx
  have az := iv.2.2 _ _ _ hg hk lg mul _ _ _ ha hx hz ax kz
  have lt : ∀ t u, s.mem t T → Graph s j t u → Graph s l t u := by
    intro t u ht ju
    obtain ⟨v,gv⟩ := ((ag.1 _).mp hg).2.1 _ (ft.1 _ ht)
    exact (hl _ _).mpr ⟨v,gv,mt _ _ _ ht gv ju⟩
  obtain rfl := ea _ _ _ _ _ _ ha ft at' hj lg lt ay az hy hz
  exact ⟨k,hk,fk,kz⟩

theorem suborbitTags (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (rx : OnRank s G W A S X B)
    (ea : Agreeing s G W X B) (loc : Local s G W U X B)
    (ff : Tower.Fin s W F) (pk : Pairable s K)
    (cl : Classes s G X B H) (em : Embeds s H K) :
    ∃ f, SuborbitTags s G X B F K f := by
  have sy := simultaneous h ag rx rx
  have pt := partition h sy (identity_member h ag) cl
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h X X
  obtain ⟨R,hr⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t Q ∧
      ∃ x y, t = s.pair x y ∧ FixRelation s G B F x y := by separate_fo h
  have sl (V) (hv : s.mem V H) : ∃ f, Compress s V K R f := by
    obtain ⟨a,ha,av⟩ := (cl _).mp hv
    obtain ⟨T,ft,_,at'⟩ := loc _ ha
    obtain ⟨r,tr,er⟩ := recordTag h pk ag ff ft
    obtain ⟨Z,hz⟩ := TreeRec.pairBox h X K
    obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t Z ∧
      ∃ x z g, t = s.pair x z ∧ s.mem g G ∧ act s B g a x ∧ Graph s r g z := by separate_fo h
    refine ⟨f,?_,?_⟩
    · intro x hx
      obtain ⟨xx,g,hg,gx⟩ := (av _).mp hx
      obtain ⟨u,hu,gu⟩ := tr _ hg
      exact ⟨u,hu,(hf _).mpr ⟨hz _ _ xx hu,x,u,g,rfl,hg,gx,gu⟩⟩
    · intro x y z hx hy zk xz yz
      obtain ⟨_,_,_,g,e,hg,gx,gz⟩ := (hf _).mp xz
      obtain ⟨_,_,_,j,e',hj,jy,jz⟩ := (hf _).mp yz
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
      have xx := pt.1 _ hv _ hx
      have yy := pt.1 _ hv _ hy
      exact (hr _).mpr ⟨hq _ _ xx yy,x,y,rfl,orbit_agree h b ag (inherited h rx)
        ea ff ft ha at' hg hj xx yy gx jy (er _ _ _ hg hj zk gz jz)⟩
  obtain ⟨f,tf,ef⟩ := coverCompress h pk pt.1 pt.2.1 em sl
  refine ⟨f,tf,?_⟩
  intro x y z hx hy hz xz yz
  obtain ⟨_,_,_,e,r⟩ := (hr _).mp (ef _ _ _ hx hy hz xz yz)
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact r

theorem trace_sub {A' V I I' : M} (h : Models s) (nx : Next s G S X B Y A')
    (tg : SuborbitTags s G X B F K f) (hu : s.mem U Y) (hv : s.mem V Y)
    (hold : Holds s G A' V F) (tu : Trace s K f U I) (tv : Trace s K f V I')
    (sub : Tower.Sub s I I') : Tower.Sub s U V := by
  intro x hx
  have xx := ((nx.1 _).mp hu).1 _ hx
  obtain ⟨a,ha,xa⟩ := tg.1 _ xx
  obtain ⟨_,y,hy,ya⟩ := (tv _).mp (sub _ ((tu _).mpr ⟨ha,x,hx,xa⟩))
  have yy := ((nx.1 _).mp hv).1 _ hy
  obtain ⟨k,hk,fk,xy⟩ := tg.2 _ _ _ xx yy ha xa ya
  exact ((transfer h nx.2 hk hv hv).mp (hold _ hk fk) _ _ xx yy xy).mpr hy

theorem fixed_bound {A' : M} (h : Models s) (nx : Next s G S X B Y A')
    (tg : SuborbitTags s G X B F K f) (pw : ∀ t, s.mem t P ↔ Tower.Sub s t K)
    (sub : Tower.Sub s Z Y) (fix : ∀ x, s.mem x Z → Holds s G A' x F) :
    Embeds s Z P := by
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h Z P
  obtain ⟨j,hj⟩ : ∃ j, ∀ t, s.mem t j ↔ s.mem t Q ∧
    ∃ U I, t = s.pair U I ∧ Trace s K f U I := by separate_fo h
  have entry (U I) (ui : Graph s j U I) : Trace s K f U I := by
    obtain ⟨_,_,_,e,tr⟩ := (hj _).mp ui
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact tr
  refine ⟨j,?_,?_⟩
  · intro U hu
    obtain ⟨I,tr⟩ : ∃ I, Trace s K f U I := by unfold Trace; separate_fo h
    have ip := (pw _).mpr (fun _ e => ((tr _).mp e).1)
    exact ⟨I,ip,(hj _).mpr ⟨hq _ _ hu ip,U,I,rfl,tr⟩⟩
  · intro U V I J hu hv _ _ ui vj
    have tu := entry _ _ ui
    have tv := entry _ _ vj
    constructor
    · rintro rfl
      exact h.ext fun a => (tu a).trans (tv a).symm
    · rintro rfl
      exact h.ext fun a => ⟨trace_sub h nx tg (sub _ hu) (sub _ hv) (fix _ hv) tu tv
        (fun _ e => e) a,trace_sub h nx tg (sub _ hv) (sub _ hu) (fix _ hu) tv tu (fun _ e => e) a⟩

end ZF.Orbit
