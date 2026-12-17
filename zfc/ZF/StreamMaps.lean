import ZF.StreamEvents
import ZF.Cylinder

/-!
# The basis of prefix agreement and its two continuous maps

The relations are sets of pairs of streams. A larger radius refines both
members of any given pair of basic relations.
-/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra Product
variable {M : Type} (s : Str M)

def Encoded (I J : M) (R : M → M → Prop) :=
  ∀ z, s.mem z J ↔ ∃ x y, s.mem x I ∧ s.mem y I ∧ R x y ∧ z = s.pair x y

def Basic (N I G : M) :=
  ∀ J, s.mem J G ↔ ∃ n, s.mem n N ∧ Encoded s I J (Near s n)

def Continuous (I : M) (R : M → M → Prop) :=
  ∀ n m x y z w, Num s n → Succ s n m →
    s.mem x I → s.mem y I → s.mem z I → s.mem w I →
    Near s m x y → R x z → R y w → Near s n z w

variable {s} {N n m I G J K S D A x y z w : M} {R : M → M → Prop}

theorem Encoded.entry (h : Models s) (code : Encoded s I J R) :
    Graph s J x y ↔ s.mem x I ∧ s.mem y I ∧ R x y := by
  constructor
  · intro e
    obtain ⟨a,b,ha,hb,r,eq⟩ := (code _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨ha,hb,r⟩
  · rintro ⟨hx,hy,r⟩
    exact (code _).mpr ⟨x,y,hx,hy,r,rfl⟩

theorem Encoded.map (h : Models s) (code : Encoded s I J R)
    (tot : ∀ x, s.mem x I → ∃ y, s.mem y I ∧ R x y)
    (uniq : ∀ x y z, s.mem x I → s.mem y I → s.mem z I → R x y → R x z → y = z) :
    MapInto s I I J := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,r⟩ := tot x hx
    exact ⟨y,(Encoded.entry h code).mpr ⟨hx,hy,r⟩⟩
  · intro x y z hx ey ez
    obtain ⟨_,hy,ry⟩ := (Encoded.entry h code).mp ey
    obtain ⟨_,hz,rz⟩ := (Encoded.entry h code).mp ez
    exact uniq x y z hx hy hz ry rz
  · intro a ha
    obtain ⟨x,y,hx,hy,_,eq⟩ := (code _).mp ha
    exact ⟨x,y,hx,hy,eq⟩

theorem near_code (h : Models s) (I n : M) : ∃ J, Encoded s I J (Near s n) := by
  obtain ⟨B,hB⟩ := pairBox h I I
  obtain ⟨J,hJ⟩ : ∃ J, ∀ z, s.mem z J ↔ s.mem z B ∧
      ∃ x y, s.mem x I ∧ s.mem y I ∧ Near s n x y ∧ z = s.pair x y := by separate_fo h
  refine ⟨J,fun z => (hJ _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨x,y,hx,hy,_,rfl⟩ := e
  exact hB _ _ hx hy

theorem basis (h : Models s) (N I : M) : ∃ G, Basic s N I G := by
  obtain ⟨B,hB⟩ := pairBox h I I
  obtain ⟨W,hW⟩ := h.power B
  obtain ⟨G,hG⟩ : ∃ G, ∀ J, s.mem J G ↔ s.mem J W ∧
      ∃ n, s.mem n N ∧ Encoded s I J (Near s n) := by separate_fo h
  refine ⟨G,fun J => (hG _).trans ⟨And.right,fun e => ⟨(hW _).mpr ?_,e⟩⟩⟩
  obtain ⟨n,_,code⟩ := e
  intro z hz
  obtain ⟨x,y,hx,hy,_,rfl⟩ := (code _).mp hz
  exact hB _ _ hx hy

theorem refine_code (jn : Encoded s I J (Near s n)) (km : Encoded s I K (Near s m))
    (nm : Sub s n m) : Sub s K J := by
  intro a ha
  obtain ⟨x,y,hx,hy,near,rfl⟩ := (km _).mp ha
  exact (jn _).mpr ⟨x,y,hx,hy,Near.mono near nm,rfl⟩

theorem Basic.base (h : Models s) (onat : Omega s N) (bg : Basic s N I G) : Cyl.Base s G := by
  obtain ⟨J,hJ⟩ := near_code h I s.zero
  refine ⟨⟨J,(bg _).mpr ⟨_,(onat _).mpr (numZero s),hJ⟩⟩,?_⟩
  intro A B ha hb
  obtain ⟨n,ni,an⟩ := (bg _).mp ha
  obtain ⟨m,mi,bm⟩ := (bg _).mp hb
  have nn := (onat _).mp ni
  have nm := (onat _).mp mi
  rcases comparable h nn nm with le|lt
  · exact ⟨B,hb,refine_code an bm (fun i hi => strip (numGood h nm).1 le hi),fun _ => id⟩
  · exact ⟨A,ha,fun _ => id,refine_code bm an (fun i hi => (numGood h nn).1 _ _ lt hi)⟩

theorem Basic.radius (h : Models s) (onat : Omega s N) (bg : Basic s N I G)
    (loc : Cyl.LocalSet s I G A) : ∃ n, Num s n ∧ Radius s I n A := by
  obtain ⟨J,hJ,e⟩ := loc
  obtain ⟨n,ni,code⟩ := (bg _).mp hJ
  exact ⟨n,(onat _).mp ni,fun x y hx hy xy => e x y hx hy
    ((Encoded.entry h code).mpr ⟨hx,hy,xy⟩)⟩

theorem order (h : Models s) (onat : Omega s N) (bg : Basic s N I G)
    (code : Encoded s I A R) (map : MapInto s I I A) (cont : Continuous s I R) :
    Cyl.OrderMap s I G A := by
  refine ⟨map,fun J hj => ?_⟩
  obtain ⟨n,ni,jn⟩ := (bg _).mp hj
  obtain ⟨m,sn⟩ := h.adjoin n n
  obtain ⟨K,km⟩ := near_code h I m
  have nn := (onat _).mp ni
  refine ⟨K,(bg _).mpr ⟨m,(onat _).mpr (succNum h nn sn),km⟩,?_⟩
  intro x y z w hx hy xy xz yw
  obtain ⟨_,hz,rz⟩ := (Encoded.entry h code).mp xz
  obtain ⟨_,hw,rw⟩ := (Encoded.entry h code).mp yw
  exact (Encoded.entry h jn).mpr ⟨hz,hw,cont _ _ _ _ _ _ nn sn hx hy hz hw
    ((Encoded.entry h km).mp xy).2.2 rz rw⟩

theorem forward (h : Models s) (onat : Omega s N) (idx : Index s N I)
    (bg : Basic s N I G) : ∃ S, Encoded s I S (Step s N) ∧ Cyl.OrderMap s I G S := by
  obtain ⟨B,hB⟩ := pairBox h I I
  obtain ⟨S,hS⟩ : ∃ S, ∀ z, s.mem z S ↔ s.mem z B ∧
      ∃ x y, s.mem x I ∧ s.mem y I ∧ Step s N x y ∧ z = s.pair x y := by separate_fo h
  have code : Encoded s I S (Step s N) := by
    refine fun z => (hS _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨x,y,hx,hy,_,rfl⟩ := e
    exact hB _ _ hx hy
  refine ⟨S,code,order h onat bg code (Encoded.map h code ?_ ?_) ?_⟩
  · intro x hx
    obtain ⟨y,ty,xy⟩ := Step.total h onat ((idx _).mp hx)
    exact ⟨y,(idx _).mpr ty,xy⟩
  · intro x y z hx hy hz
    exact Step.unique h onat ((idx _).mp hx) ((idx _).mp hy) ((idx _).mp hz)
  · intro n m x y z w nn sn hx hy hz hw
    exact step_local h onat nn sn ((idx _).mp hx) ((idx _).mp hy)
      ((idx _).mp hz) ((idx _).mp hw)

theorem backward (h : Models s) (onat : Omega s N) (idx : Index s N I)
    (bg : Basic s N I G) : ∃ D, Encoded s I D (Back s N) ∧ Cyl.OrderMap s I G D := by
  obtain ⟨B,hB⟩ := pairBox h I I
  obtain ⟨D,hD⟩ : ∃ D, ∀ z, s.mem z D ↔ s.mem z B ∧
      ∃ x y, s.mem x I ∧ s.mem y I ∧ Back s N x y ∧ z = s.pair x y := by separate_fo h
  have code : Encoded s I D (Back s N) := by
    refine fun z => (hD _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨x,y,hx,hy,_,rfl⟩ := e
    exact hB _ _ hx hy
  refine ⟨D,code,order h onat bg code (Encoded.map h code ?_ ?_) ?_⟩
  · intro x hx
    obtain ⟨y,ty,xy⟩ := Back.total h onat ((idx _).mp hx)
    exact ⟨y,(idx _).mpr ty,xy⟩
  · intro x y z hx hy hz
    exact Back.unique h onat ((idx _).mp hx) ((idx _).mp hy) ((idx _).mp hz)
  · intro n m x y z w nn sn hx hy hz hw
    exact back_local h onat nn sn ((idx _).mp hx) ((idx _).mp hy)
      ((idx _).mp hz) ((idx _).mp hw)

end ZF.Stream
