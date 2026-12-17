import ZF.RadiusForward
import ZF.RestorePath

/-!
# The exact range of the translation argument

On a changed ray the source cutoff must be at least the final
radius. This ensures bijection at the boundary. Colour reflection is
proved only on the strictly inner balls, where changed rays have no
bottom vertices. No reverse implication about outer colours is used.
-/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Delta (U P V n : M) :=
  ∀ i a d b, Num s i → Graph s U i a → Graph s P i d → Graph s V i b →
    Plus s a d b ∧ (d ≠ s.zero → Up s a n)

variable {s} {N L C D J W E σ P U V X Y H K T S p q x y z i j k l d n m u v : M}

theorem Plus.cancel (e : Plus s k d l) (h : Models s) (nk : Num s k) (nm : Num s m)
    (nd : Num s d) (f : Plus s m d l) : k=m := by
  rcases (e.ord h nm nd f).mp (.inl rfl) with rfl|km
  · rfl
  rcases (f.ord h nk nd e).mp (.inl rfl) with eq|mk
  · exact eq.symm
  · exact (h.mem_irrefl _ ((numGood h nm).1 _ _ km mk)).elim

theorem byRay (_h : Models s) (b : Built s N L C D J W E) (pr : Tower.Profile s N P)
    (ni : Num s i) : ∃ d, Num s d ∧ Graph s P i d := by
  obtain ⟨d,hd,pi⟩ := pr.2.1 _ ((b.omega _).mpr ni)
  exact ⟨d,(b.omega _).mp hd,pi⟩

theorem Delta.member (de : Delta s U P V n) (h : Models s) (b : Built s N L C D J W E)
    (us : UpIso s W E σ) (sp : Slide s W σ P p) (pr : Tower.Profile s N P)
    (pu : Tower.Profile s N U) (pv : Tower.Profile s N V)
    (ru : Tower.Region s W U X) (rv : Tower.Region s W V Y)
    (a : Balls s W X H) (c : Balls s W Y K) (nj : Num s j)
    (ht : Graph s H j T) (hs : Graph s K j S) (xy : Graph s p x y) :
    s.mem x T ↔ s.mem y S := by
  obtain ⟨hx,hy,i,k,d,px,pi,_⟩ := sp.read h xy
  obtain ⟨ni,nk⟩ := px.num h b hx
  obtain ⟨e,_,ue⟩ := byRay h b pu ni
  obtain ⟨f,_,vf⟩ := byRay h b pv ni
  have nd := profileAt h b pr pi
  obtain ⟨l,nl,kl,py⟩ := sp.position h b us pr xy px pi
  obtain ⟨r,nr,kr,_⟩ := plusFacts h nk nj
  obtain ⟨t,_,lt,_⟩ := plusFacts h nl nj
  have rt := kr.swap h nj nd kl lt
  rw [ballLevel h b pu ru a nj ht hx px ue kr,ballLevel h b pv rv c nj hs hy py vf lt]
  exact ((de i e d f ni ue pi vf).1.ord h nr nd rt).symm

theorem Delta.onto (de : Delta s U P V n) (h : Models s) (b : Built s N L C D J W E)
    (us : UpIso s W E σ) (sp : Slide s W σ P p) (pr : Tower.Profile s N P)
    (pu : Tower.Profile s N U) (pv : Tower.Profile s N V)
    (rv : Tower.Region s W V Y) (c : Balls s W Y K) (_nn : Num s n)
    (nj : Num s j) (jn : Up s n j) (hs : Graph s K j S) (ys : s.mem y S) :
    ∃ x, Graph s p x y := by
  have hy := (c.tail h b (regionTail h rv) nj hs).1 _ ys
  obtain ⟨i,k,ni,nk,py⟩ := b.position hy
  obtain ⟨e,ne,ue⟩ := byRay h b pu ni
  obtain ⟨f,_,vf⟩ := byRay h b pv ni
  obtain ⟨d,nd,pi⟩ := byRay h b pr ni
  obtain ⟨ef,cond⟩ := de _ _ _ _ ni ue pi vf
  have dk : Up s k d := by
    by_cases zd : d = s.zero
    · exact zd.symm ▸ (numGood h nk).2.1
    obtain ⟨r,nr,kr,_⟩ := plusFacts h nk nj
    obtain ⟨t,_,jt,_⟩ := plusFacts h nj nd
    have fr := (ballLevel h b pv rv c nj hs hy py vf kr).mp ys
    have je := leTrans h ne jn (cond zd)
    have tf := (jt.ord h ne nd ef).mpr je
    exact ((jt.comm h nj nd).ord h nk nj kr).mp (leTrans h nr tf fr)
  obtain ⟨x,hx,xy⟩ := advanceOnto h b us nd hy py dk
  obtain ⟨l,m,_,nm,px⟩ := b.position hx
  obtain ⟨t,_,mt,_⟩ := plusFacts h nm nd
  have li := ((xy.along h us nd hx px mt).unique h py).1
  subst l
  exact ⟨x,(sp _).mpr ⟨x,y,i,m,d,rfl,hx,hy,px,pi,xy⟩⟩

theorem Delta.reflect (de : Delta s U P V n) (h : Models s) (b : Built s N L C D J W E)
    (us : UpIso s W E σ) (sp : Slide s W σ P p) (pr : Tower.Profile s N P)
    (pu : Tower.Profile s N U) (pv : Tower.Profile s N V)
    (ru : Tower.Region s W U X) (a : Balls s W X H) (nj : Num s j)
    (jn : s.mem j n) (ht : Graph s H j T) : Reflect s T p := by
  intro x y z w xt _ xy zw like
  obtain ⟨hx,_,i,k,d,px,pi,ax⟩ := sp.read h xy
  obtain ⟨hz,_,i',m,d',pz,pi',az⟩ := sp.read h zw
  obtain ⟨ni,nk⟩ := px.num h b hx
  have nm := (pz.num h b hz).2
  have nd := profileAt h b pr pi
  obtain ⟨l,_,kl,py⟩ := sp.position h b us pr xy px pi
  obtain ⟨l',_,ml,pw⟩ := sp.position h b us pr zw pz pi'
  obtain ⟨rfl,rfl⟩ := (like.position py).unique h pw
  obtain rfl := pr.2.2 _ _ _ pi pi'
  obtain rfl := kl.cancel h nk nm nd ml
  by_cases zd : d = s.zero
  · subst d
    rw [ax.zero,az.zero] at like
    exact like
  apply px.like h pz
  intro eq
  subst k
  obtain ⟨e,_,ue⟩ := byRay h b pu ni
  obtain ⟨f,_,vf⟩ := byRay h b pv ni
  have en := (de _ _ _ _ ni ue pi vf).2 zd
  have ej := (ballLevel h b pu ru a nj ht hx px ue (plusLeftZero h nj)).mp xt
  exact h.mem_irrefl _ (strip (numGood h nj).1 (leTrans h nj en ej) jn)

theorem translate (h : Models s) (b : Built s N L C D J W E) (us : UpIso s W E σ)
    (sp : Slide s W σ P p) (pr : Tower.Profile s N P) (pu : Tower.Profile s N U)
    (pv : Tower.Profile s N V) (ru : Tower.Region s W U X) (rv : Tower.Region s W V Y)
    (nn : Num s n) (delta : Delta s U P V n) : Restore.Translate s W E X Y n p := by
  obtain ⟨H,a⟩ := balls h W X
  obtain ⟨K,c⟩ := balls h W Y
  obtain ⟨q,r⟩ := reverse_data h p
  have fw := forward h b us sp pr
  refine ⟨fw,H,K,q,a,c,r,?_⟩
  intro j T S jn ht hs
  have nj : Num s j := jn.elim (fun e => e.symm ▸ nn) (numLt h nn)
  have mem := fun {x y} (xy : Graph s p x y) =>
    delta.member h b us sp pr pu pv ru rv a c nj ht hs xy
  refine ⟨⟨?_,?_,fun _ _ _ _ _ _ => fw.1.eq,fun _ _ _ _ _ _ => fw.1.inj⟩,?_⟩
  · intro x xt
    obtain ⟨y,_,xy⟩ := fw.2.1 _ ((a.tail h b (regionTail h ru) nj ht).1 _ xt)
    exact ⟨y,(mem xy).mp xt,xy⟩
  · intro y ys
    obtain ⟨x,xy⟩ := delta.onto h b us sp pr pu pv rv c nn nj jn hs ys
    exact ⟨x,(mem xy).mpr ys,xy⟩
  · intro lt
    refine ⟨delta.reflect h b us sp pr pu pv ru a nj lt ht,?_⟩
    intro y x w z _ _ yx wz like
    have xy := (r.2 _ _).mp yx
    have zw := (r.2 _ _).mp wz
    exact fw.2.2 _ _ _ _ (sp.read h xy).1 (sp.read h zw).1 xy zw like

end ZF.Ray
