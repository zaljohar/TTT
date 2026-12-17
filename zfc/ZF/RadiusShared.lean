import ZF.RadiusTravel

/-! The forward image prescription needs only preservation of like
colours. Its domain may simultaneously cover supports from two balls. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Shared (G X A Y B p U C V D q : M) :=
  ∀ g x u, s.mem g G → s.mem x X → s.mem u U → ∃ j, s.mem j G ∧
    (∀ z y w, s.mem z X → s.mem y Y → s.mem w Y → Tower.act s A g x z →
      Graph s p x y → Graph s p z w → Tower.act s B j y w) ∧
    (∀ z y w, s.mem z U → s.mem y V → s.mem w V → Tower.act s C g u z →
      Graph s q u y → Graph s q z w → Tower.act s D j y w)

def Forward (W E p : M) :=
  Diagram s E p ∧
  (∀ x, s.mem x W → ∃ y, s.mem y W ∧ Graph s p x y) ∧
  (∀ x y z w, s.mem x W → s.mem z W → Graph s p x y → Graph s p z w →
    Like s x z → Like s y w)

variable {s} {N L I J K W E G R X A Y B U C V D P Q p q f F g : M}

theorem pushExtension (h : Models s) (b : Built s N L I J K W E)
    (ag : Automorphisms s W E G R) (fw : Forward s W E f) (hg : s.mem g G)
    (ff : Tower.Fin s W F) : ∃ j, s.mem j G ∧ Square s f F g j := by
  have ga := (ag.1 _).mp hg
  obtain ⟨T,ft,bt⟩ := finMap h ff f (fun _ _ _ => fw.1.eq)
  obtain ⟨r,rv⟩ := reverse_data h f
  obtain ⟨Z,hZ⟩ := TreeRec.pairBox h W W
  obtain ⟨a,ha⟩ : ∃ a, ∀ t, s.mem t a ↔ s.mem t Z ∧
      ∃ y w, t = s.pair y w ∧ s.mem y T ∧ s.mem w W ∧ Pulled s r g y w := by separate_fo h
  have d := fw.1.rev rv
  have read {y w} (yw : Graph s a y w) : Pulled s r g y w := by
    obtain ⟨_,u,v,e,_,_,p⟩ := (ha _).mp yw
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact p
  have da : Diagram s E a := fun _ _ _ _ ab cd => d.pull ga (read ab) (read cd)
  obtain ⟨j,hj,aj⟩ := extendDiagram h (finiteExtension h b ag) da ft ft (by
    intro t ht
    obtain ⟨_,y,w,rfl,yt,hw,x,z,yx,xz,wz⟩ := (ha _).mp ht
    obtain ⟨hx,hz,co⟩ := ga.entry h xz
    exact ⟨y,w,rfl,.inl yt,hw,fw.2.2 _ _ _ _ hx hz ((rv.2 _ _).mp yx) ((rv.2 _ _).mp wz) co⟩)
  refine ⟨j,hj,?_⟩
  intro x hx
  obtain ⟨y,hy,xy⟩ := fw.2.1 _ (ff.1 _ hx)
  obtain ⟨z,xz⟩ := ga.2.1 _ (ff.1 _ hx)
  obtain ⟨w,hw,zw⟩ := fw.2.1 _ (ga.entry h xz).2.1
  exact ⟨y,z,w,xy,xz,zw,aj _ ((ha _).mpr ⟨hZ _ _ hy hw,y,w,rfl,bt _ _ hx hy xy,hw,
    x,z,(rv.2 _ _).mpr xy,xz,(rv.2 _ _).mpr zw⟩)⟩

theorem shared (h : Models s) (b : Built s N L I J K W E)
    (ag : Automorphisms s W E G R) (fw : Forward s W E f)
    (lx : Local s G W P X A) (lu : Local s G W Q U C)
    (xp : Travel s G W P f X A Y B p) (uq : Travel s G W Q f U C V D q) :
    Shared s G X A Y B p U C V D q := by
  intro g x u hg hx hu
  obtain ⟨F,ff,sf,xf⟩ := lx x hx
  obtain ⟨T,ft,st,ut⟩ := lu u hu
  obtain ⟨Z,fz,fz',tz⟩ := Tower.finUnion h ff ft
  obtain ⟨j,hj,sq⟩ := pushExtension h b ag fw hg fz
  refine ⟨j,hj,?_,?_⟩
  · intro z y w hz hy hw gx xy zw
    exact xp _ _ _ _ _ _ _ hx hy hz hw xy zw ff sf xf hg hj (fun a ha => sq _ (fz' a ha)) gx
  · intro z y w hz hy hw gu uy zw
    exact uq _ _ _ _ _ _ _ hu hy hz hw uy zw ft st ut hg hj (fun a ha => sq _ (tz a ha)) gu

end ZF.Ray
