import ZF.BethModelPure
import ZF.Streams
import ZF.CylShift

/-! Internal size bounds for the local representatives and their quotient. -/
namespace ZF.Beth
open TreeRec Stage Code Product Cyl
variable {M : Type} {s : Str M} {L N I G U S D T V F Q p W H b B : M}

theorem Closed.index (cl : Closed s L) (h : Models s) (ns : s.mem N L)
    (idx : Stream.Index s N I) : s.mem I L := by
  obtain ⟨A,as',box⟩ := cl.box h ns ns
  obtain ⟨P,ps,pow⟩ := cl.power as'
  have seq {x} (tx : Stream.Seq s N x) : s.mem x P := by
    apply (pow _).mpr
    intro z hz
    obtain ⟨i,k,ni,nk,rfl⟩ := tx.1 _ hz
    exact box i k ni nk
  apply cl.rel h ps ps
  intro x hx
  obtain ⟨a,f,eq,ta,tf⟩ := (idx _).mp hx
  exact ⟨a,f,eq,seq ta,seq (Stream.seq_of_tuple tf)⟩

theorem Closed.basis (cl : Closed s L) (h : Models s) (is' : s.mem I L)
    (bg : Stream.Basic s N I G) : s.mem G L := by
  obtain ⟨A,as',box⟩ := cl.box h is' is'
  obtain ⟨P,ps,pow⟩ := cl.power as'
  apply cl.sub ps
  intro J hj
  obtain ⟨_,_,ej⟩ := (bg _).mp hj
  apply (pow _).mpr
  intro z hz
  obtain ⟨i,j,hi,hj,_,rfl⟩ := (ej _).mp hz
  exact box i j hi hj

theorem Closed.filter (cl : Closed s L) (is' : s.mem I L)
    (hu : Ultra.IsUltra s I U) : s.mem U L := by
  obtain ⟨P,ps,pow⟩ := cl.power is'
  exact cl.sub ps (fun x hx => (pow _).mpr (hu.1.2.1 x hx))

theorem Closed.fn (cl : Closed s L) (h : Models s) (is' : s.mem I L)
    (ws : s.mem W L) {f : M} (mf : MapInto s I W f) : s.mem f L := by
  apply cl.rel h is' ws
  intro z hz
  obtain ⟨i,x,hi,hx,e⟩ := mf.2 _ hz
  exact ⟨i,x,e,hi,hx⟩

theorem Closed.future (cl : Closed s L) (h : Models s)
    (is' : s.mem I L) (fd : Stream.FutureDomain s I T) : s.mem T L := by
  obtain ⟨A,ha,tr,ia,_⟩ := cl.hull is' is'
  apply cl.rel h is' ha
  intro z hz
  obtain ⟨x,p,f,eq,hx,rfl⟩ := fd _ hz
  obtain ⟨C,hC⟩ := h.pairing p f
  have ca := tr _ _ (tr _ _ ia hx) ((h.kap _ _ _).mpr (.inr hC))
  exact ⟨_,f,eq,hx,tr _ _ ca ((hC _).mpr (.inr rfl))⟩

theorem Closed.representatives (cl : Closed s L) (h : Models s)
    (is' : s.mem I L) (ws : s.mem W L) (sp : LocalSpace s I G W F) : s.mem F L := by
  obtain ⟨A,as',box⟩ := cl.box h is' ws
  obtain ⟨P,ps,pow⟩ := cl.power as'
  apply cl.sub ps
  intro f hf
  apply (pow _).mpr
  intro z hz
  obtain ⟨i,x,hi,hx,rfl⟩ := ((sp _).mp hf).1.2 _ hz
  exact box i x hi hx

theorem Closed.quotient (cl : Closed s L) (fs : s.mem F L)
    (classes : Classes s U F Q) : s.mem Q L := by
  obtain ⟨P,ps,pow⟩ := cl.power fs
  apply cl.sub ps
  intro A ha
  obtain ⟨_,_,cls⟩ := (classes _).mp ha
  exact (pow _).mpr (fun x hx => ((cls x).mp hx).1)

theorem Closed.projection (cl : Closed s L) (h : Models s) (fs : s.mem F L)
    (qs : s.mem Q L) (pr : Projection s F Q p) : s.mem p L := by
  apply cl.rel h fs qs
  intro z hz
  obtain ⟨x,y,e,hy,hx,_⟩ := (pr _).mp hz
  exact ⟨x,y,e,hx,hy⟩

theorem Closed.read (cl : Closed s L) (h : Models s) (hs : s.mem H L)
    (qs : s.mem Q L) (sy : Syntax s (store s b) H) (pr : Projection s F Q p)
    (rd : Read s b U V p B) : ∃ R, s.mem R L ∧ Read s b U V p R := by
  obtain ⟨A,as',aa⟩ := cl.box h hs hs
  obtain ⟨C,cs,cc⟩ := cl.box h qs qs
  obtain ⟨R,rs,eq⟩ := cl.restrictPairs h as' cs B
  refine ⟨R,rs,?_⟩
  intro k l f g x y nk nl fx gy
  have xx := ((pr.atPair h _ _).mp fx).1
  have yy := ((pr.atPair h _ _).mp gy).1
  exact (eq _ _ (aa _ _ (sy.2.2.2.2.1 _ nk) (sy.2.2.2.2.1 _ nl)) (cc _ _ xx yy)).trans
    (rd _ _ _ _ _ _ nk nl fx gy)

theorem Closed.shift (cl : Closed s L) (h : Models s) (qs : s.mem Q L)
    {f : M} (perm : Iter.Permutation s Q f) (law : Iter.ShiftLaw s b Q B f) :
    ∃ r, s.mem r L ∧ Iter.Permutation s Q r ∧ Iter.ShiftLaw s b Q B r := by
  obtain ⟨r,rs,eq⟩ := cl.restrictPairs h qs qs f
  refine ⟨r,rs,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := perm.1 _ hx
    exact ⟨y,hy,(eq _ _ hx hy).mpr e⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := perm.2.1 _ hy
    exact ⟨x,hx,(eq _ _ hx hy).mpr e⟩
  · intro x y z hx hy hz a b
    exact perm.2.2.1 _ _ _ hx hy hz ((eq _ _ hx hy).mp a) ((eq _ _ hx hz).mp b)
  · intro x y z hx hy hz a b
    exact perm.2.2.2 _ _ _ hx hy hz ((eq _ _ hx hz).mp a) ((eq _ _ hy hz).mp b)
  · intro i j x y u v ni nj hx hy hu hv a b
    exact law _ _ _ _ _ _ ni nj hx hy hu hv ((eq _ _ hx hu).mp a) ((eq _ _ hy hv).mp b)

end ZF.Beth
