import ZF.RadiusAdvance
import ZF.RestoreBase

/-! The same raywise maps compose on the nose, and distinct bottom
colours may coincide after a positive shift. -/
namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M}
  {N L C D J W E σ P Q R p q r x y z i j k l d n m u v : M}

theorem profileAt (h : Models s) (b : Built s N L C D J W E) (pr : Tower.Profile s N P)
    (pi : Graph s P i d) : Num s d := by
  obtain ⟨_,_,e,_,hd⟩ := pr.1 _ pi
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact (b.omega _).mp hd

theorem Like.position (co : Like s x y) (px : Position s x i k) : Position s y i k := by
  obtain ⟨c,hc,ca⟩ := px
  exact ⟨c,(co c).mp hc,ca⟩

theorem Position.like (px : Position s x i k) (h : Models s) (py : Position s y i k)
    (ne : k ≠ s.zero) : Like s x y := by
  obtain ⟨c,hc,ca⟩ := px
  obtain ⟨d,hd,da⟩ := py
  have eq := (ca.resolve_right (fun e => ne e.1)).trans
    (da.resolve_right (fun e => ne e.1)).symm
  subst d
  exact fun e => ⟨fun f => hc.unique h f ▸ hd,fun f => hd.unique h f ▸ hc⟩

theorem Position.apart (px : Position s x i k) (h : Models s) (b : Built s N L C D J W E)
    (py : Position s y j l) (ne : i ≠ j) : x ≠ y ∧ ¬Edge s E x y := by
  constructor
  · intro e
    subst y
    exact ne (px.unique h py).1
  · obtain ⟨c,hc,ca⟩ := px
    obtain ⟨d,hd,da⟩ := py
    exact fun e => ne ((allow_at h ca da).mp (Extend.may_touch h b.edges hc hd e)).1

theorem Slide.position (sp : Slide s W σ P p) (h : Models s) (b : Built s N L C D J W E)
    (us : UpIso s W E σ) (pr : Tower.Profile s N P) (xy : Graph s p x y)
    (px : Position s x i k) (pi : Graph s P i d) :
    ∃ l, Num s l ∧ Plus s k d l ∧ Position s y i l := by
  have hx := (sp.read h xy).1
  have nd := profileAt h b pr pi
  obtain ⟨l,nl,kl,_⟩ := plusFacts h (px.num h b hx).2 nd
  exact ⟨l,nl,kl,(sp.atPos h pr xy px pi).along h us nd hx px kl⟩

theorem forward (h : Models s) (b : Built s N L C D J W E) (us : UpIso s W E σ)
    (sp : Slide s W σ P p) (pr : Tower.Profile s N P) : Forward s W E p := by
  refine ⟨?_,?_,?_⟩
  · intro x y u v xy uv
    obtain ⟨hx,_,i,k,d,px,pi,ax⟩ := sp.read h xy
    obtain ⟨hu,_,j,l,m,pu,pj,au⟩ := sp.read h uv
    by_cases eq : i=j
    · subst j
      obtain rfl := pr.2.2 _ _ _ pi pj
      exact ax.diagram h us (profileAt h b pr pi) hx hu au
    obtain ⟨_,_,_,py⟩ := sp.position h b us pr xy px pi
    obtain ⟨_,_,_,pv⟩ := sp.position h b us pr uv pu pj
    obtain ⟨a,c⟩ := px.apart h b pu eq
    obtain ⟨a',c'⟩ := py.apart h b pv eq
    exact ⟨iff_of_false a a',iff_of_false c c'⟩
  · intro x hx
    obtain ⟨i,k,ni,_,px⟩ := b.position hx
    obtain ⟨d,hd,pi⟩ := pr.2.1 _ ((b.omega _).mpr ni)
    have nd := (b.omega _).mp hd
    obtain ⟨y,ax⟩ := advance h us x nd
    have hy := ax.mem h us nd hx
    exact ⟨y,hy,(sp _).mpr ⟨x,y,i,k,d,rfl,hx,hy,px,pi,ax⟩⟩
  · intro x y u v hx hu xy uv like
    obtain ⟨_,_,i,k,d,px,pi,ax⟩ := sp.read h xy
    have pu := like.position px
    have au := sp.atPos h pr uv pu pi
    obtain ⟨l,_,kl,py⟩ := sp.position h b us pr xy px pi
    have nd := profileAt h b pr pi
    have pv := au.along h us nd hu pu kl
    rcases splitNum h nd with e|⟨n,nn,sn⟩
    · subst d
      rw [ax.zero,au.zero]
      exact like
    obtain ⟨a,_,sa⟩ := kl.prev nn sn
    exact py.like h pv (fun e => h.empty _ (e ▸ succMem sa))

theorem follow (h : Models s) (b : Built s N L C D J W E) (us : UpIso s W E σ)
    (pr : Tower.Profile s N P) (qr : Tower.Profile s N Q) (rr : Tower.Profile s N R)
    (sp : Slide s W σ P p) (sq : Slide s W σ Q q) (sr : Slide s W σ R r)
    (sum : ∀ i a d b, Num s i → Graph s P i a → Graph s Q i d → Graph s R i b → Plus s a d b)
    (X Y Z : M) : Restore.Follows s X Y Z p q r := by
  intro x y z _ _ _ xy yz
  obtain ⟨hx,hy,i,k,a,px,pa,ax⟩ := sp.read h xy
  obtain ⟨_,hz,_⟩ := sq.read h yz
  obtain ⟨_,_,_,py⟩ := sp.position h b us pr xy px pa
  have ni := (px.num h b hx).1
  obtain ⟨d,hd,qd⟩ := qr.2.1 _ ((b.omega _).mpr ni)
  obtain ⟨m,_,rm⟩ := rr.2.1 _ ((b.omega _).mpr ni)
  have az := ax.thenStep h us (profileAt h b pr pa) ((b.omega _).mp hd)
    hy (sq.atPos h qr yz py qd) (sum _ _ _ _ ni pa qd rm)
  exact (sr _).mpr ⟨x,z,i,k,m,rfl,hx,hz,px,rm,az⟩

end ZF.Ray
