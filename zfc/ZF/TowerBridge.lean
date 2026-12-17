import ZF.Tower
import ZF.SupportBase

/-!
# Transport to a common carrier

Two adjacent ranks may use different coordinate bijections. At the common
endpoint all links refer to the same permutation table. This proof uses
Separation in the underlying structure to move a supported subset onto its
intrinsic rank. No external subset is supplied as a witness.
-/
namespace ZF.Tower
open Code Code.Support Stage
variable {M : Type} (s : Str M)

def Bij (u X p : M) : Prop :=
  (∀ x, s.mem x u → ∃ a, s.mem a X ∧ Graph s p x a) ∧
  (∀ a, s.mem a X → ∃ x, s.mem x u ∧ Graph s p x a) ∧
  (∀ x a b, s.mem x u → s.mem a X → s.mem b X → Graph s p x a → Graph s p x b → a = b) ∧
  (∀ x y a, s.mem x u → s.mem y u → s.mem a X → Graph s p x a → Graph s p y a → x = y)

def Transport (G u T k X A p : M) : Prop :=
  ∀ g x y a b, s.mem g G → s.mem x u → s.mem y u → s.mem a X → s.mem b X →
    Graph s p x a → Graph s p y b → (Act s T g k x y ↔ act s A g a b)

def Coordinates (G u T k E X A Y B p q : M) : Prop :=
  Bij s u X p ∧ Bij s u Y q ∧
  Transport s G u T k X A p ∧ Transport s G u T (su s k) Y B q ∧
  ∀ x y a b, s.mem x u → s.mem y u → s.mem a X → s.mem b Y →
    Graph s p x a → Graph s q y b → (Edge s E k x y ↔ s.mem a b)

variable {s} {G S u T k E X A Y B p q : M}

theorem transferPerm {g : M} (hg : s.mem g G) (pg : Perm s X A g)
    (bi : Bij s u X p) (tr : Transport s G u T k X A p) : ActBij s u T g k := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    obtain ⟨b,hb,ab⟩ := pg.1 _ ha
    obtain ⟨y,hy,yb⟩ := bi.2.1 _ hb
    exact ⟨y,hy,(tr _ _ _ _ _ hg hx hy ha hb xa yb).mpr ab⟩
  · intro y hy
    obtain ⟨b,hb,yb⟩ := bi.1 _ hy
    obtain ⟨a,ha,ab⟩ := pg.2.1 _ hb
    obtain ⟨x,hx,xa⟩ := bi.2.1 _ ha
    exact ⟨x,hx,(tr _ _ _ _ _ hg hx hy ha hb xa yb).mpr ab⟩
  · intro x y z hx hy hz xy xz
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    obtain ⟨b,hb,yb⟩ := bi.1 _ hy
    obtain ⟨w,hw,zw⟩ := bi.1 _ hz
    have he := pg.2.2.1 _ _ _ ha hb hw ((tr _ _ _ _ _ hg hx hy ha hb xa yb).mp xy)
      ((tr _ _ _ _ _ hg hx hz ha hw xa zw).mp xz)
    subst w
    exact bi.2.2.2 _ _ _ hy hz hb yb zw
  · intro x y z hx hy hz xz yz
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    obtain ⟨b,hb,yb⟩ := bi.1 _ hy
    obtain ⟨w,hw,zw⟩ := bi.1 _ hz
    have he := pg.2.2.2 _ _ _ ha hb hw ((tr _ _ _ _ _ hg hx hz ha hw xa zw).mp xz)
      ((tr _ _ _ _ _ hg hy hz hb hw yb zw).mp yz)
    subst b
    exact bi.2.2.2 _ _ _ hx hy ha xa yb

theorem at_of_coordinates (h : Models s) (bg : Basis s G S)
    (ac : Action s G S X A) (fix : Fixed s G S X A)
    (nx : Next s G S X A Y B) (co : Coordinates s G u T k E X A Y B p q) :
    At s u E G S T k := by
  obtain ⟨bi,bj,tr,tj,edge⟩ := co
  refine ⟨fun _ hg => transferPerm hg (ac.1 _ hg) bi tr,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    obtain ⟨F,hf,fx⟩ := fix _ ha
    refine ⟨F,hf,?_⟩
    intro g hgf
    have hg := bg.2.1 _ hf _ hgf
    exact (tr _ _ _ _ _ hg hx hx ha ha xa xa).mpr (fx _ hg hgf)
  · intro g x y z w hg hx hy hz hw xz yw
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    obtain ⟨b,hb,yb⟩ := bj.1 _ hy
    obtain ⟨d,hd,zd⟩ := bi.1 _ hz
    obtain ⟨e,he,we⟩ := bj.1 _ hw
    have ad := (tr _ _ _ _ _ hg hx hz ha hd xa zd).mp xz
    have be := (tj _ _ _ _ _ hg hy hw hb he yb we).mp yw
    have mem := (transfer h nx.2 hg hb he).mp be _ _ ha hd ad
    exact (edge _ _ _ _ hx hy ha hb xa yb).trans
      (mem.trans (edge _ _ _ _ hz hw hd he zd we).symm)
  · intro y z hy hz ec
    obtain ⟨a,ha,ya⟩ := bj.1 _ hy
    obtain ⟨b,hb,zb⟩ := bj.1 _ hz
    have eq : a = b := by
      apply h.ext
      intro w
      by_cases hw : s.mem w X
      · obtain ⟨x,hx,xw⟩ := bi.2.1 _ hw
        exact (edge _ _ _ _ hx hy hw ha xw ya).symm.trans
          ((ec _ hx).trans (edge _ _ _ _ hx hz hw hb xw zb))
      · exact ⟨fun e => (hw (((nx.1 _).mp ha).1 _ e)).elim,
          fun e => (hw (((nx.1 _).mp hb).1 _ e)).elim⟩
    subst b
    exact bj.2.2.2 _ _ _ hy hz ha ya zb
  · intro U D sub hd stable
    obtain ⟨V,hv⟩ : ∃ V, ∀ a, s.mem a V ↔ s.mem a X ∧ ∃ x, s.mem x U ∧ Graph s p x a := by
      separate_fo h
    have iffV (x a) (hx : s.mem x u) (ha : s.mem a X) (xa : Graph s p x a) :
        s.mem a V ↔ s.mem x U := by
      refine (hv a).trans ⟨?_,fun e => ⟨ha,x,e,xa⟩⟩
      rintro ⟨_,z,hz,za⟩
      exact (bi.2.2.2 _ _ _ hx (sub _ hz) ha xa za).symm ▸ hz
    have hV : s.mem V Y := by
      apply (nx.1 _).mpr
      refine ⟨fun _ e => ((hv _).mp e).1,D,hd,?_⟩
      intro g hg hgd a b ha hb ab
      obtain ⟨x,hx,xa⟩ := bi.2.1 _ ha
      obtain ⟨y,hy,yb⟩ := bi.2.1 _ hb
      have xy := (tr _ _ _ _ _ hg hx hy ha hb xa yb).mpr ab
      exact (iffV _ _ hx ha xa).trans
        ((stable _ _ _ hgd hx hy xy).trans (iffV _ _ hy hb yb).symm)
    obtain ⟨z,hz,zv⟩ := bj.2.1 _ hV
    refine ⟨z,hz,?_⟩
    intro x hx
    obtain ⟨a,ha,xa⟩ := bi.1 _ hx
    exact (edge _ _ _ _ hx hz ha hV xa zv).trans (iffV _ _ hx ha xa)

/-- Each window may have its own tower and its own coordinates. The
membership family E is the same throughout. -/
def Charts (s : Str M) (b u E : M) : Prop :=
  ∃ I, Cover s b I ∧ ∀ J, s.mem J I → ∃ G S T, Basis s G S ∧
    ∀ k, (store s b).num k → s.mem k J → ∃ X A Y B p q,
      Action s G S X A ∧ Fixed s G S X A ∧ Next s G S X A Y B ∧
        Coordinates s G u T k E X A Y B p q

theorem windows {b : M} (h : Models s) (hc : Charts s b u E) : Windows s b u E := by
  obtain ⟨I,cv,all⟩ := hc
  refine ⟨I,cv,fun J hj => ?_⟩
  obtain ⟨G,S,T,bg,lev⟩ := all J hj
  refine ⟨G,S,T,bg,?_⟩
  intro k nk hk
  obtain ⟨_,_,_,_,_,_,ac,fx,nx,co⟩ := lev k nk hk
  exact at_of_coordinates h bg ac fx nx co

def bridgeSpec (s : Str M) := ∀ b u E, Charts s b u E → Windows s b u E

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def bridgeSentence : Sentence bridgeSpec := by reify_fo
theorem bridgeClosed : bridgeSentence.form.Closed := by check_fo_closed
theorem pure_bridge : Proves PureZFC (purify bridgeSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ s h v
  exact (bridgeSentence.correct _ _).mpr (fun _ _ _ => windows h)

end ZF.Tower
