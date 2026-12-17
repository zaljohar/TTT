import ZF.OrbitRanks
import ZF.CardinalSB

/-! Internal comparison by total relations whose images cannot collide.
No assumption of functionality is needed before applying Choice. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def PairingMap (K p : M) :=
  (∀ x y, s.mem x K → s.mem y K → ∃ z, s.mem z K ∧ act s p x y z) ∧
  ∀ x y u v z, s.mem x K → s.mem y K → s.mem u K → s.mem v K → s.mem z K →
    act s p x y z → act s p u v z → x = u ∧ y = v

def Pairable (K : M) :=
  (∃ x y, s.mem x K ∧ s.mem y K ∧ x ≠ y) ∧ ∃ p, PairingMap s K p

def Tags (X K f : M) := ∀ x, s.mem x X → ∃ u, s.mem u K ∧ Graph s f x u
def Distinct (X K f : M) := ∀ x y u, s.mem x X → s.mem y X → s.mem u K →
  Graph s f x u → Graph s f y u → x = y

def Fields (K f x D : M) := ∀ u, s.mem u D ↔ s.mem u K ∧ Graph s f x u

def Compress (X K R f : M) := Tags s X K f ∧ ∀ x y u, s.mem x X → s.mem y X → s.mem u K →
  Graph s f x u → Graph s f y u → Graph s R x y

def Candidates (K R P U V : M) :=
  ∀ f, s.mem f V ↔ s.mem f P ∧ Compress s U K R f
def SelectedMap (K R P c U f : M) := ∃ V, Candidates s K R P U V ∧ Graph s c V f

variable {s} {X K R f p Y D L F J : M}

theorem tags_embed (h : Models s) (t : Tags s X K f) (d : Distinct s X K f) :
    Embeds s X K := by
  obtain ⟨P,hp⟩ := h.power K
  obtain ⟨c,hc⟩ := h.choice P
  obtain ⟨U,hu⟩ := TreeRec.pairBox h X K
  obtain ⟨a,ha⟩ : ∃ a, ∀ z, s.mem z a ↔ s.mem z U ∧
      ∃ x u D, z = s.pair x u ∧ Fields s K f x D ∧ Graph s c D u := by separate_fo h
  have one (x) (hx : s.mem x X) : ∃ u, s.mem u K ∧ Graph s f x u ∧
      ∀ v, s.mem v K → (Graph s a x v ↔ v = u) := by
    obtain ⟨D,hd⟩ : ∃ D, Fields s K f x D := by unfold Fields; separate_fo h
    obtain ⟨u,hu'⟩ := t _ hx
    obtain ⟨v,hv,eq⟩ := hc D ((hp _).mpr (fun y hy => ((hd y).mp hy).1))
      ⟨u,(hd _).mpr hu'⟩
    obtain ⟨vk,fx⟩ := (hd _).mp hv
    refine ⟨v,vk,fx,fun w hw => ⟨?_,fun e => (ha _).mpr
      ⟨hu _ _ hx hw,x,w,D,rfl,hd,(eq _).mpr e⟩⟩⟩
    intro aw
    obtain ⟨_,y,z,B,e,hb,gg⟩ := (ha _).mp aw
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain rfl := h.ext fun z => (hb z).trans (hd z).symm
    exact (eq _).mp gg
  refine ⟨a,fun x hx => ?_,?_⟩
  · obtain ⟨u,hu',_,e⟩ := one _ hx
    exact ⟨u,hu',(e u hu').mpr rfl⟩
  · intro x y u v hx hy hu' hv xu yv
    obtain ⟨w,_,fx,ew⟩ := one _ hx
    obtain ⟨z,_,fy,ez⟩ := one _ hy
    obtain rfl := (ew _ hu').mp xu
    obtain rfl := (ez _ hv).mp yv
    exact ⟨by rintro rfl; exact ((ew _ hv).mp yv).symm,by rintro rfl; exact d _ _ _ hx hy hu' fx fy⟩

theorem joinTags (h : Models s) (pm : PairingMap s K p) {g : M}
    (a : Tags s X K f) (b : Tags s X K g) :
    ∃ j, Tags s X K j ∧ ∀ x y z, s.mem z K → Graph s j x z → Graph s j y z →
      ∃ u v, s.mem u K ∧ s.mem v K ∧ Graph s f x u ∧ Graph s f y u ∧
        Graph s g x v ∧ Graph s g y v := by
  obtain ⟨D,hd⟩ := TreeRec.pairBox h X K
  obtain ⟨j,hj⟩ : ∃ j, ∀ t, s.mem t j ↔ s.mem t D ∧
    ∃ x z u v, t = s.pair x z ∧ s.mem u K ∧ s.mem v K ∧
      Graph s f x u ∧ Graph s g x v ∧ act s p u v z := by separate_fo h
  refine ⟨j,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,xu⟩ := a _ hx
    obtain ⟨v,hv,xv⟩ := b _ hx
    obtain ⟨z,hz,zz⟩ := pm.1 _ _ hu hv
    exact ⟨z,hz,(hj _).mpr ⟨hd _ _ hx hz,x,z,u,v,rfl,hu,hv,xu,xv,zz⟩⟩
  · intro x y z hz xz yz
    obtain ⟨_,_,_,u,v,e,hu,hv,xu,xv,zz⟩ := (hj _).mp xz
    obtain ⟨_,_,_,c,d,e',hc,hd',yc,yd,z'⟩ := (hj _).mp yz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ hu hv hc hd' hz zz z'
    exact ⟨_,_,hu,hv,xu,yc,xv,yd⟩

theorem combine (h : Models s) (pm : PairingMap s K p) {g : M}
    (a : Tags s X K f) (b : Tags s X K g)
    (inj : ∀ x y u v, s.mem x X → s.mem y X → s.mem u K → s.mem v K →
      Graph s f x u → Graph s f y u → Graph s g x v → Graph s g y v → x = y) :
    Embeds s X K := by
  obtain ⟨j,t,eq⟩ := joinTags h pm a b
  apply tags_embed h t
  intro x y z hx hy hz xz yz
  obtain ⟨u,v,hu,hv,xu,yu,xv,yv⟩ := eq _ _ _ hz xz yz
  exact inj _ _ _ _ hx hy hu hv xu yu xv yv

theorem embeds_trans (h : Models s) (a : Embeds s X Y) (b : Embeds s Y K) :
    Embeds s X K := by
  obtain ⟨f,hf,fi⟩ := a
  obtain ⟨g,hg,gi⟩ := b
  obtain ⟨D,hd⟩ := TreeRec.pairBox h X K
  obtain ⟨j,hj⟩ : ∃ j, ∀ t, s.mem t j ↔ s.mem t D ∧
    ∃ x y z, t = s.pair x z ∧ s.mem y Y ∧ Graph s f x y ∧ Graph s g y z := by separate_fo h
  refine ⟨j,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,xy⟩ := hf _ hx
    obtain ⟨z,hz,yz⟩ := hg _ hy
    exact ⟨z,hz,(hj _).mpr ⟨hd _ _ hx hz,x,y,z,rfl,hy,xy,yz⟩⟩
  · intro x u z v hx hu hz hv xz uv
    obtain ⟨_,_,y,_,e,hy,xy,yz⟩ := (hj _).mp xz
    obtain ⟨_,_,b,_,e',hb,ub,bv⟩ := (hj _).mp uv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    exact (fi _ _ _ _ hx hu hy hb xy ub).trans (gi _ _ _ _ hy hb hz hv yz bv)

theorem region_maps (h : Models s) (sub : ∀ U, s.mem U D → Tower.Sub s U X)
    (sl : ∀ U, s.mem U D → ∃ f, Compress s U K R f) :
    ∃ P c, ∀ U, s.mem U D → ∃ f, Compress s U K R f ∧
      ∀ g, SelectedMap s K R P c U g ↔ g = f := by
  obtain ⟨B,hb⟩ := TreeRec.pairBox h X K
  obtain ⟨P,hp⟩ := h.power B
  obtain ⟨Q,hq⟩ := h.power P
  obtain ⟨c,hc⟩ := h.choice Q
  refine ⟨P,c,?_⟩
  intro U hu
  obtain ⟨f,hf⟩ := sl _ hu
  obtain ⟨g,hg⟩ : ∃ g, ∀ t, s.mem t g ↔ s.mem t B ∧ s.mem t f := by separate_fo h
  have cg : Compress s U K R g := by
    constructor
    · intro x hx
      obtain ⟨u,uk,xu⟩ := hf.1 _ hx
      exact ⟨u,uk,(hg _).mpr ⟨hb _ _ (sub _ hu _ hx) uk,xu⟩⟩
    · exact fun _ _ _ hx hy hz xz yz => hf.2 _ _ _ hx hy hz ((hg _).mp xz).2 ((hg _).mp yz).2
  obtain ⟨V,hv⟩ : ∃ V, Candidates s K R P U V := by unfold Candidates; separate_fo h
  obtain ⟨j,hj,eq⟩ := hc V ((hq _).mpr (fun t ht => ((hv _).mp ht).1))
    ⟨g,(hv _).mpr ⟨(hp _).mpr (fun _ e => ((hg _).mp e).1),cg⟩⟩
  refine ⟨j,((hv _).mp hj).2,fun k => ⟨?_,fun e => ⟨V,hv,(eq _).mpr e⟩⟩⟩
  rintro ⟨T,ht,e⟩
  obtain rfl := h.ext fun z => (ht z).trans (hv z).symm
  exact (eq _).mp e

theorem coverCompress (h : Models s) (pk : Pairable s K)
    (sub : ∀ U, s.mem U D → Tower.Sub s U X)
    (cov : ∀ x, s.mem x X → ∃ U, s.mem U D ∧ s.mem x U)
    (dk : Embeds s D K) (sl : ∀ U, s.mem U D → ∃ f, Compress s U K R f) :
    ∃ f, Compress s X K R f := by
  obtain ⟨p,pm⟩ := pk.2
  obtain ⟨P,c,mp⟩ := region_maps h sub sl
  obtain ⟨a,ta,ia⟩ := dk
  obtain ⟨B,hb⟩ := TreeRec.pairBox h X K
  obtain ⟨j,hj⟩ : ∃ j, ∀ t, s.mem t j ↔ s.mem t B ∧
    ∃ x z U f u v, t = s.pair x z ∧ s.mem U D ∧ s.mem x U ∧ SelectedMap s K R P c U f ∧
      s.mem u K ∧ s.mem v K ∧ Graph s a U u ∧ Graph s f x v ∧ act s p u v z := by separate_fo h
  refine ⟨j,?_,?_⟩
  · intro x hx
    obtain ⟨U,hu,xu⟩ := cov _ hx
    obtain ⟨f,hf,ef⟩ := mp _ hu
    obtain ⟨u,uk,uu⟩ := ta _ hu
    obtain ⟨v,vk,xv⟩ := hf.1 _ xu
    obtain ⟨z,zk,pz⟩ := pm.1 _ _ uk vk
    exact ⟨z,zk,(hj _).mpr ⟨hb _ _ hx zk,x,z,U,f,u,v,rfl,hu,xu,(ef _).mpr rfl,uk,vk,uu,xv,pz⟩⟩
  · intro x y z _ _ zk xz yz
    obtain ⟨_,_,_,U,f,u,v,e,hu,xu,sf,uk,vk,uu,xv,pz⟩ := (hj _).mp xz
    obtain ⟨_,_,_,V,g,r,t,e',hv,yv,sg,rk,tk,vr,yt,pz'⟩ := (hj _).mp yz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ uk vk rk tk zk pz pz'
    obtain rfl := (ia _ _ _ _ hu hv uk uk uu vr).mpr rfl
    obtain ⟨m,hm,em⟩ := mp _ hu
    obtain rfl := (em _).mp sf
    obtain rfl := (em _).mp sg
    exact hm.2 _ _ _ xu yv vk xv yt

theorem coverBound (h : Models s) (pk : Pairable s K)
    (sub : ∀ U, s.mem U D → Tower.Sub s U X)
    (cov : ∀ x, s.mem x X → ∃ U, s.mem U D ∧ s.mem x U)
    (dk : Embeds s D K) (sl : ∀ U, s.mem U D → Embeds s U K) : Embeds s X K := by
  obtain ⟨B,hb⟩ := TreeRec.pairBox h X X
  obtain ⟨R,hr⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t B ∧ ∃ x, t = s.pair x x := by separate_fo h
  obtain ⟨f,tf,cf⟩ := coverCompress (R := R) h pk sub cov dk (by
    intro U hu
    obtain ⟨f,hf,fi⟩ := sl _ hu
    exact ⟨f,hf,fun x y u hx hy uk xu yu =>
      (hr _).mpr ⟨hb _ _ (sub _ hu _ hx) (sub _ hu _ hy),x,
        congrArg (s.pair x) ((fi _ _ _ _ hx hy uk uk xu yu).mpr rfl).symm⟩⟩)
  apply tags_embed h tf
  intro x y u hx hy uk xu yu
  obtain ⟨_,a,e⟩ := (hr _).mp (cf _ _ _ hx hy uk xu yu)
  obtain ⟨xa,ya⟩ := h.pair_inj.mp e
  exact xa.trans ya.symm
end ZF.Orbit
