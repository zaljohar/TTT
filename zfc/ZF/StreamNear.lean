import ZF.StreamStep

/-!
# Uniform locality in both directions

Looking one entry further suffices for one step in either direction.
For two points with identical futures, moving right increases the length
of the common past by one.
-/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra
variable {M : Type} {s : Str M} {N x y z w p f q g r d i j n m : M}

theorem Near.read (h : Models s) (e : Near s n (s.pair p f) (s.pair q g)) :
    Prefix s n p q ∧ Prefix s n f g := by
  obtain ⟨a,b,c,d,e₁,e₂,pf⟩ := e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₁
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₂
  exact pf

theorem Near.mono (e : Near s n x y) (mn : Sub s m n) : Near s m x y := by
  obtain ⟨p,f,q,g,rfl,rfl,pq,fg⟩ := e
  exact ⟨p,f,q,g,rfl,rfl,fun i _ hi => pq i _ (mn _ hi),fun i _ hi => fg i _ (mn _ hi)⟩

theorem Near.flip (e : Near s n x y) : Near s n y x := by
  obtain ⟨p,f,q,g,rfl,rfl,pq,fg⟩ := e
  exact ⟨q,g,p,f,rfl,rfl,fun i k hi => (pq i k hi).symm,fun i k hi => (fg i k hi).symm⟩

theorem Coupled.near (e : Coupled s n x y) : Near s n x y := by
  obtain ⟨p,f,q,rfl,rfl,pq⟩ := e
  exact ⟨p,f,q,f,rfl,rfl,pq,fun _ _ _ => Iff.rfl⟩

theorem pref_tail (h : Models s) (onat : Omega s N) (nn : Num s n)
    (sn : Succ s n m) (pf : Prefix s m p q) (pr : Follows s N p r) (qd : Follows s N q d) :
    Prefix s n r d := by
  intro i k hi
  have ni := lower h onat nn _ hi
  obtain ⟨j,sj⟩ := h.adjoin i i
  have jm := promote sn ((numGood h nn).2.2.1 i j hi sj)
  exact (pr i j k ni sj).trans ((pf j k jm).trans (qd i j k ni sj).symm)

theorem pref_cons (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (pf : Prefix s n p q) (rp : Follows s N r p) (dq : Follows s N d q)
    (hd : ∀ k, Graph s r s.zero k ↔ Graph s d s.zero k) : Prefix s m r d := by
  intro i k hi
  have ni := lower h onat (succNum h nn sn) _ hi
  rcases cases_num h onat ni with rfl|⟨j,nj,sj⟩
  · exact hd k
  have jn := strip (numGood h nn).1 ((sn _).mp hi).symm (succMem sj)
  exact (rp _ _ _ nj sj).symm.trans ((pf j k jn).trans (dq _ _ _ nj sj))

theorem heads {k l : M} (tp : Seq s N p) (tq : Seq s N q)
    (fp : Graph s f s.zero k) (gq : Graph s g s.zero l)
    (ep : Graph s p s.zero k) (eq : Graph s q s.zero l)
    (tg : Seq s N g) (e : ∀ a, Graph s f s.zero a ↔ Graph s g s.zero a) :
    ∀ a, Graph s p s.zero a ↔ Graph s q s.zero a := by
  obtain rfl := tg.2.2 _ _ _ ((e k).mp fp) gq
  exact fun a => ⟨fun pa => tp.2.2 _ _ _ ep pa ▸ eq,fun qa => tq.2.2 _ _ _ eq qa ▸ ep⟩

theorem step_local (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (tx : Point s N x) (ty : Point s N y) (tz : Point s N z) (tw : Point s N w)
    (e : Near s m x y) (xz : Step s N x z) (yw : Step s N y w) : Near s n z w := by
  obtain ⟨p,f,rfl,_,_⟩ := tx
  obtain ⟨q,g,rfl,_,tg⟩ := ty
  obtain ⟨r,a,rfl,tr,_⟩ := tz
  obtain ⟨d,b,rfl,td,_⟩ := tw
  obtain ⟨k,fk,rk,rp,fa⟩ := Step.read h xz
  obtain ⟨l,gl,dl,dq,gb⟩ := Step.read h yw
  obtain ⟨pq,fg⟩ := Near.read h e
  have sub : Sub s n m := fun _ hi => (sn _).mpr (.inl hi)
  have hp := heads tr td fk gl rk dl (seq_of_tuple tg)
    (fun _ => fg _ _ (promote sn (numGood h nn).2.1))
  have pre := pref_cons h onat nn sn (Near.read h (Near.mono e sub)).1 rp dq hp
  exact ⟨r,a,d,b,rfl,rfl,fun i _ hi => pre i _ (sub _ hi),pref_tail h onat nn sn fg fa gb⟩

theorem unstep_local (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (tx : Point s N x) (ty : Point s N y) (tz : Point s N z) (tw : Point s N w)
    (e : Near s m z w) (xz : Step s N x z) (yw : Step s N y w) : Near s n x y := by
  obtain ⟨p,f,rfl,_,tf⟩ := tx
  obtain ⟨q,g,rfl,_,tg⟩ := ty
  obtain ⟨r,a,rfl,_,_⟩ := tz
  obtain ⟨d,b,rfl,td,_⟩ := tw
  obtain ⟨k,fk,rk,rp,fa⟩ := Step.read h xz
  obtain ⟨l,gl,dl,dq,gb⟩ := Step.read h yw
  obtain ⟨rd,_⟩ := Near.read h e
  have sub : Sub s n m := fun _ hi => (sn _).mpr (.inl hi)
  have hp := heads (seq_of_tuple tf) (seq_of_tuple tg) rk dl fk gl td
    (fun _ => rd _ _ (promote sn (numGood h nn).2.1))
  have pre := pref_cons h onat nn sn (Near.read h (Near.mono e sub)).2 fa gb hp
  exact ⟨p,f,q,g,rfl,rfl,pref_tail h onat nn sn rd rp dq,fun i _ hi => pre i _ (sub _ hi)⟩

theorem gate_local (h : Models s) (zm : s.mem s.zero m) (e : Near s m x y) (gx : Gate s x) :
    Gate s y := by
  obtain ⟨p,f,q,g,rfl,rfl,pq,fg⟩ := e
  obtain ⟨p',f',k,l,eq,pk,fl,kl⟩ := gx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨q,g,k,l,rfl,(pq _ _ zm).mp pk,(fg _ _ zm).mp fl,kl⟩

theorem back_local (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (tx : Point s N x) (ty : Point s N y) (tz : Point s N z) (tw : Point s N w)
    (e : Near s m x y) (xz : Back s N x z) (yw : Back s N y w) : Near s n z w := by
  have zm := promote sn (numGood h nn).2.1
  rcases xz with zx|⟨nx,rfl⟩ <;> rcases yw with wy|⟨ny,rfl⟩
  · exact unstep_local h onat nn sn tz tw tx ty e zx wy
  · exact (ny (gate_local h zm e (Step.gate h onat tz tx zx))).elim
  · exact (nx (gate_local h zm (Near.flip e) (Step.gate h onat tw ty wy))).elim
  · exact Near.mono e (fun _ hi => (sn _).mpr (.inl hi))

theorem synchronize (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (tx : Point s N x) (tz : Point s N z) (tw : Point s N w)
    (e : Coupled s n x y) (xz : Step s N x z) (yw : Step s N y w) : Coupled s m z w := by
  obtain ⟨p,f,q,rfl,rfl,pq⟩ := e
  have tf := (components h tx).2
  obtain ⟨r,a,rfl,tr,ta⟩ := tz
  obtain ⟨d,b,rfl,td,tb⟩ := tw
  obtain ⟨k,fk,rk,rp,fa⟩ := Step.read h xz
  obtain ⟨l,fl,dl,dq,fb⟩ := Step.read h yw
  obtain rfl := Seq.tail_unique h (seq_of_tuple ta) (seq_of_tuple tb) fa fb
  have hp := heads tr td fk fl rk dl (seq_of_tuple tf) (fun _ => Iff.rfl)
  exact ⟨r,a,d,rfl,rfl,pref_cons h onat nn sn pq rp dq hp⟩

end ZF.Stream
