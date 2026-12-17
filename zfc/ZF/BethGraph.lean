import ZF.BethLimit
import ZF.GraphLaws

/-! One block for the palette and one more for the address recursion.
An entire set bounded by one of these blocks belongs to the next. -/
namespace ZF.Beth
open Stage TreeRec
variable {M : Type} {s : Str M} {N B C D L R P F J W E X Y i : M}

theorem Closed.small_power (cl : Closed s B) (h : Models s) (hx : s.mem X B)
    (cond : ∀ z, s.mem z Y → Sub s z X) : s.mem Y B := by
  obtain ⟨U,hu,pu⟩ := cl.power hx
  exact cl.sub hu fun _ e => (pu _).mpr (cond _ e)

theorem Closed.levels (cl : Closed s B) (h : Models s) (ns : s.mem N B)
    (it : Iterates s N (Ray.PowerStep s) R) (ni : Num s i) (ix : Graph s R i X) :
    s.mem X B := by
  obtain ⟨A,ha⟩ := numbers h
  obtain ⟨U,hu⟩ : ∃ U, ∀ n, s.mem n U ↔ s.mem n A ∧
    ∀ Y, Graph s R n Y → s.mem Y B := by separate_fo h
  have ind : Ind s U := by
    refine ⟨(hu _).mpr ⟨(ha _).mpr (numZero s),?_⟩,?_⟩
    · intro Y yz
      exact ((it.2.2.1 _).mp yz).symm ▸ ns
    intro n hn
    obtain ⟨na,g⟩ := (hu _).mp hn
    have nn := (ha _).mp na
    obtain ⟨m,sm⟩ := h.adjoin n n
    obtain ⟨Z,hz⟩ := it.2.1 _ nn
    have nz := (hz _).mpr rfl
    refine ⟨m,(hu _).mpr ⟨(ha _).mpr (succNum h nn sm),?_⟩,sm⟩
    intro Y my
    have p := (it.2.2.2 _ _ _ _ nn sm nz).mp my
    exact cl.small_power h (g _ nz) fun u => (p u).mp
  exact ((hu i).mp (ni _ ind)).2 _ ix

theorem colours (h : Models s) (cl : Closed s B) (ns : s.mem N B)
    (bl : Ray.Built s N R P F J W E) : Sub s P B := by
  have z := cl.trans ns ((bl.omega _).mpr (numZero s))
  intro c hc
  rcases (bl.palette c).mp hc with ⟨i,k,ni,nk,rfl⟩|⟨i,A,x,ni,_,ia,xa,rfl⟩
  · exact cl.pair z (cl.pair (cl.trans ns ni) (cl.trans ns nk))
  · have sm := cl.levels h ns bl.powers ((bl.omega _).mp ni) ia
    exact cl.pair (cl.pair z z) (cl.pair (cl.trans ns ni) (cl.trans sm xa))

theorem address_step (h : Models s) (cl : Closed s C) (ps : s.mem P C)
    (is' : s.mem i C) (xs : s.mem X C) (st : Ray.AddressStep s P i X Y) :
    s.mem Y C := by
  obtain ⟨A,ha,pa⟩ := cl.power xs
  obtain ⟨T,ht,bt⟩ := cl.box h xs ha
  obtain ⟨D,hd,bd⟩ := cl.box h ps ht
  obtain ⟨U,hu,_,iu,_⟩ := cl.hull is' is'
  obtain ⟨V,hv,bv⟩ := cl.box h hu hd
  obtain ⟨Z,hz,tr,xz,vz⟩ := cl.hull xs hv
  apply cl.sub hz
  intro x hx
  rcases (st x).mp hx with e|⟨c,b,Q,hc,hb,q,rfl⟩
  · exact tr _ _ xz e
  · exact tr _ _ vz (bv _ _ iu (bd _ _ hc (bt _ _ hb ((pa _).mpr q))))

theorem addresses (h : Models s) (cl : Closed s C) (ns : s.mem N C) (ps : s.mem P C)
    (bl : Ray.Built s N R P F J W E) (ni : Num s i) (ix : Graph s F i X) : s.mem X C := by
  have it := bl.addresses
  obtain ⟨U,hu⟩ : ∃ U, ∀ n, s.mem n U ↔ s.mem n N ∧ ∀ Y, Graph s F n Y → s.mem Y C := by
    separate_fo h
  have ind : Ind s U := by
    refine ⟨(hu _).mpr ⟨(bl.omega _).mpr (numZero s),?_⟩,?_⟩
    · intro Z z
      exact ((it.2.2.1 _).mp z).symm ▸ ns
    intro n hn
    obtain ⟨na,g⟩ := (hu _).mp hn
    have nn := (bl.omega _).mp na
    obtain ⟨m,sm⟩ := h.adjoin n n
    obtain ⟨Z,hz⟩ := it.2.1 _ nn
    have nz := (hz _).mpr rfl
    refine ⟨m,(hu _).mpr ⟨(bl.omega _).mpr (succNum h nn sm),?_⟩,sm⟩
    exact fun Y my => address_step h cl ps (cl.trans ns na) (g Z nz)
      ((it.2.2.2 _ _ _ _ nn sm nz).mp my)
  exact ((hu i).mp (ni U ind)).2 _ ix

theorem graph_data (h : Models s) (four : Four s N B C D L)
    (bl : Ray.Built s N R P F J W E) :
    s.mem N B ∧ s.mem P C ∧ s.mem W D ∧ s.mem R D ∧ s.mem F D ∧ s.mem J D ∧ s.mem E D := by
  obtain ⟨cb,cc,cd,_⟩ := four.closures h
  have nb := four.2.1.start h
  have bc := four.2.2.1.start h
  have dc := four.2.2.2.1.start h
  have nc := cc.trans bc nb
  have nd := cd.trans dc nc
  have pc := cc.sub bc (colours h cb nb bl)
  have ws : s.mem W D := by
    apply cd.sub dc
    intro x hx
    obtain ⟨i,ni,Y,iy,c,b,A,hc,hb,sub,rfl⟩ := (bl.vertices _).mp hx
    have yc := addresses h cc nc pc bl ((bl.omega _).mp ni) iy
    exact cc.pair (cc.trans nc ni) (cc.pair (cc.trans pc hc) (cc.pair (cc.trans yc hb) (cc.sub yc sub)))
  refine ⟨nb,pc,ws,cd.rel h nd (cd.trans dc bc) ?_,cd.rel h nd dc ?_,?_,cd.rel h ws ws ?_⟩
  · intro z hz
    obtain ⟨i,X,ni,rfl⟩ := bl.powers.1 _ hz
    exact ⟨i,X,rfl,(bl.omega _).mpr ni,cb.levels h nb bl.powers ni hz⟩
  · intro z hz
    obtain ⟨i,X,ni,rfl⟩ := bl.addresses.1 _ hz
    exact ⟨i,X,rfl,(bl.omega _).mpr ni,addresses h cc nc pc bl ni hz⟩
  · obtain ⟨U,us,pu⟩ := cd.power ws
    apply cd.rel h nd us
    intro z hz
    obtain ⟨i,ni,X,e,eq⟩ := (bl.slices z).mp hz
    exact ⟨i,X,e,ni,(pu _).mpr fun x hx => (bl.vertices x).mpr ⟨i,ni,(eq x).mp hx⟩⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,_,e⟩ := (bl.edges z).mp hz
    exact ⟨x,y,e,hx,hy⟩

theorem tree_small (h : Models s) (four : Four s N B C D L)
    {H : M} (good : TreeRec.Good s H) : s.mem H C := by
  obtain ⟨cb,cc,_⟩ := four.closures h
  have z := cb.trans (four.2.1.start h) ((four.1 _).mpr (numZero s))
  exact cc.sub (four.2.2.1.start h) (good.2.2.2 _ z (fun _ _ => cb.pair))

end ZF.Beth
