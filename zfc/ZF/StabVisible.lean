import ZF.RadiusView
import ZF.CountCodes
import ZF.CountPair

/-!
Visible colours inject into the orbit set via the equivariant vertex
maps. At the rank immediately preceding a retained label a, all extra
colours of ray a−1 are visible. They are indexed by the actual internal
power iterate at a−1, without a choice of external cardinal notation.
-/
namespace ZF.Stab
open Stage Tower Orbit Ray Restore
variable {M : Type} {s : Str M} {N L C D J W E G A S X f H U R Y B O T I P n m k a K : M}

lemma colour_lower (h : Models s) (ag : Automorphisms s W E G A)
    (iv : Invariant s G W A U) (ry : OnRank s G W A S Y B)
    (ec : EmbCode s G W A U Y B R) (dy : Classes s G Y B O)
    (vis : ∀ c, s.mem c T → ∃ x, s.mem x U ∧ Col s x c) : Embeds s T O := by
  have laws := Orbit.simultaneous h ag ry ry
  have pt := partition h laws (identity_member h ag) dy
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h T O
  obtain ⟨j,hj⟩ : ∃ j, ∀ z, s.mem z j ↔ s.mem z Q ∧
    ∃ c V x y, z = s.pair c V ∧ s.mem x U ∧ Col s x c ∧ Graph s R x y ∧ s.mem y V := by
    separate_fo h
  apply tags_embed h (f := j)
  · intro c ct
    obtain ⟨x,xu,cx⟩ := vis _ ct
    obtain ⟨y,yy,xy⟩ := ec.1 _ xu
    obtain ⟨V,vo,yv⟩ := pt.2.1 _ yy
    exact ⟨V,vo,(hj _).mpr ⟨hq _ _ ct vo,c,V,x,y,rfl,xu,cx,xy,yv⟩⟩
  · intro c d V _ _ vo cv dv
    obtain ⟨_,_,_,x,y,e,xu,cx,xy,yv⟩ := (hj _).mp cv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨_,_,_,u,v,e,uu,du,uv,vv⟩ := (hj _).mp dv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨g,hg,yv'⟩ := pt.2.2.1 _ _ _ vo yv vv
    obtain ⟨w,ww,xw⟩ := ((ag.permutations h).1 _ hg).1 _ (iv.1 _ xu)
    have wu := iv.2 _ _ _ hg xu ww xw
    obtain ⟨v',v'y,wv⟩ := ec.1 _ wu
    have yy := pt.1 _ vo _ yv
    have vy := pt.1 _ vo _ vv
    have yv'' := ec.2.2 _ _ _ _ _ hg xu wu yy v'y xy wv xw
    obtain rfl := (laws.1 _ hg).1.2.2.1 _ _ _ yy vy v'y yv' yv''
    obtain rfl := (ec.2.1 _ _ _ _ uu wu vy vy uv wv).mpr rfl
    have col := (((ag.1 _).mp hg).entry h ((ag.2 _ _ _).mp xw).2).2.2
    exact ((col _).mp cx).unique h du

lemma rank_lower (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Supports s G W A S) (t : Tail s W X)
    (sf : Sequence s G S X A f) (a : Balls s W X H) (nn : Num s n)
    (hu : Graph s H n U) (vy : value s f n Y B) (dy : Classes s G Y B O)
    (vis : ∀ c, s.mem c T → ∃ x, s.mem x U ∧ Col s x c) : Embeds s T O := by
  obtain ⟨R,ec⟩ := (finitecodes h b ag ss t sf a nn hu vy).1
  have ry : OnRank s G W A S Y B := ⟨X,f,n,t.inv h b ag,sf,nn,vy⟩
  exact colour_lower h ag ((a.tail h b t nn hu).inv h b ag) ry ec dy vis

theorem beth_lower (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Supports s G W A S)
    (cp : Counts s I P) (reg : Region s W P X) (sf : Sequence s G S X A f)
    (na : Num s a) (ha : s.mem a I) (pa : Graph s P a m)
    (sn : Succ s n m) (sk : Succ s k a) (lk : Large s k) (kv : Graph s L k K)
    (vy : value s f n Y B) (dy : Classes s G Y B O) : Embeds s K O := by
  have nn := numLt h (count_num h cp na pa) (succMem sn)
  have nk := numLt h na (succMem sk)
  obtain ⟨H,bl⟩ := balls h W X
  obtain ⟨U,hu'⟩ := bl.2.1 _ nn
  have hu := (hu' _).mpr rfl
  obtain ⟨T,ht⟩ : ∃ T, ∀ c, s.mem c T ↔ ∃ z, s.mem z K ∧ c = Extra s k z := by
    replace_fo h
    exact fun _ _ => ⟨_,rfl,fun _ e => e⟩
  have vis (c) (ct : s.mem c T) : ∃ x, s.mem x U ∧ Col s x c := by
    obtain ⟨z,zk,rfl⟩ := (ht _).mp ct
    have cc := (b.palette (Extra s k z)).mpr
      (.inr ⟨k,K,z,(b.omega _).mpr nk,lk,kv,zk,rfl⟩)
    have xw := b.point (numZero s) ((b.addresses.2.2.1 N).mpr rfl) cc
      ((b.omega _).mpr (numZero s)) (fun _ e => (h.empty _ e).elim)
    have cx : Col s (Point s s.zero (Extra s k z) s.zero s.zero) (Extra s k z) :=
      ⟨_,_,_,rfl⟩
    exact ⟨_,(visible h b cp reg bl na ha pa sn hu xw
      ⟨_,cx,.inr ⟨rfl,z,rfl⟩⟩).mpr (succMem sk),cx⟩
  apply embeds_trans h _ (rank_lower h b ag ss (regionTail h reg) sf bl nn hu vy dy vis)
  obtain ⟨j,hj⟩ : ∃ j, ∀ u, s.mem u j ↔ ∃ z, s.mem z K ∧ u = s.pair z (Extra s k z) := by
    replace_fo h
    exact fun _ _ => ⟨_,rfl,fun _ e => e⟩
  apply tags_embed h (f := j)
  · exact fun x xk => ⟨_,(ht _).mpr ⟨x,xk,rfl⟩,(hj _).mpr ⟨x,xk,rfl⟩⟩
  · intro x y c _ _ _ xc yc
    obtain ⟨_,_,e⟩ := (hj _).mp xc
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨_,_,e⟩ := (hj _).mp yc
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
    exact (h.pair_inj.mp (h.pair_inj.mp e').2).2

end ZF.Stab
