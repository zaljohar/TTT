import ZF.StabMarkers
import ZF.CountCodesBase

/-! A symmetry of the marked finite set must fix each test point.
A strict increase could be repeated, contradicting the existence of
a maximal element in the finite set of tests which increase. -/
namespace ZF.Stab
open Stage Ray Tower Orbit
variable {M : Type} {s : Str M} {W E G A U T X B Z D g x y z : M}

lemma Strict.trans (xy : Strict s E Z x y) (yz : Strict s E Z y z) : Strict s E Z x z := by
  obtain ⟨le,m,hm,my,mx⟩ := xy
  exact ⟨fun u hu e => yz.1 _ hu (le _ hu e),m,hm,yz.1 _ hm my,mx⟩

lemma Strict.irrefl (xx : Strict s E Z x x) : False := by
  obtain ⟨_,_,_,m,n⟩ := xx
  exact n m

lemma maximal (h : Models s) (fd : Tower.Fin s W D) (ne : ∃ u, s.mem u D) (E Z : M) :
    ∃ u, s.mem u D ∧ ∀ v, s.mem v D → ¬Strict s E Z u v := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ F, s.mem F I ↔ s.mem F P ∧
    ((∃ u, s.mem u F) → ∃ u, s.mem u F ∧ ∀ v, s.mem v F → ¬Strict s E Z u v) := by
    separate_fo h
  suffices e : s.mem D I from ((hi _).mp e).2 ne
  apply fd.2 I
  · exact (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,fun ⟨u,m⟩ => (h.empty u m).elim⟩
  intro F x B fi xw ad
  obtain ⟨fp,ih⟩ := (hi _).mp fi
  refine (hi _).mpr ⟨(hp _).mpr ?_,?_⟩
  · intro v e
    rcases (ad _).mp e with d|rfl
    · exact (hp _).mp fp _ d
    · exact xw
  intro _
  have xb := (ad _).mpr (.inr rfl)
  by_cases notmax : ∃ u, s.mem u F ∧ Strict s E Z x u
  · obtain ⟨u,uf,_⟩ := notmax
    obtain ⟨v,vf,mv⟩ := ih ⟨u,uf⟩
    by_cases vx : Strict s E Z v x
    · refine ⟨x,xb,?_⟩
      intro w wb xw'
      rcases (ad _).mp wb with wf|rfl
      · exact mv _ wf (vx.trans xw')
      · exact xw'.irrefl
    · refine ⟨v,(ad _).mpr (.inl vf),?_⟩
      intro w wb vw
      rcases (ad _).mp wb with wf|rfl
      · exact mv _ wf vw
      · exact vx vw
  · refine ⟨x,xb,?_⟩
    intro w wb xw'
    rcases (ad _).mp wb with wf|rfl
    · exact notmax ⟨w,wf,xw'⟩
    · exact xw'.irrefl

lemma UpEdge.transport {u v : M} (a : UpEdge s E x u) (e : Same s x y)
    (d : Same s u v) (ed : Edge s E v y) : UpEdge s E y v := by
  obtain ⟨_,i,k,l,⟨c,hc,ac⟩,kl,cu⟩ := a
  exact ⟨ed,i,k,l,⟨c,(e _).mp hc,ac⟩,kl,(d _).mp cu⟩

lemma transport (h : Models s) (au : Auto s W E g) {u v : M}
    (xy : Graph s g x y) (uv : Graph s g u v) :
    UpEdge s E x u ↔ UpEdge s E y v := by
  have ec : Same s x y := (au.entry h xy).2.2
  have dc : Same s u v := (au.entry h uv).2.2
  have ed := (au.2.2.2 _ _ _ _ uv xy).2
  exact ⟨fun e => e.transport ec dc (ed.mp e.1),
    fun e => e.transport ec.symm dc.symm (ed.mpr e.1)⟩

lemma no_increase (h : Models s) (fz : Tower.Fin s W Z) (au : Auto s W E g)
    (perm : ∀ u v, Graph s g u v → (s.mem u Z ↔ s.mem v Z))
    (xz : s.mem x Z) (xy : Graph s g x y) : ¬Strict s E Z x y := by
  intro inc
  obtain ⟨D,hd⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u Z ∧
    ∃ v, Graph s g u v ∧ Strict s E Z u v := by separate_fo h
  have fd := finSub h fz (T := D) (fun _ d => ((hd _).mp d).1)
  obtain ⟨u,du,mu⟩ := maximal h fd ⟨x,(hd _).mpr ⟨xz,y,xy,inc⟩⟩ E Z
  obtain ⟨uz,v,uv,lt⟩ := (hd _).mp du
  have vz := (perm _ _ uv).mp uz
  obtain ⟨w,vw⟩ := au.2.1 _ (fz.1 _ vz)
  apply mu v _ lt
  refine (hd _).mpr ⟨vz,w,vw,?_,?_⟩
  · intro m mz vm
    obtain ⟨l,lm⟩ := au.2.2.1 m (fz.1 _ mz)
    exact (transport h au vw lm).mp (lt.1 _ ((perm _ _ lm).mpr mz)
      ((transport h au uv lm).mpr vm))
  · obtain ⟨l,lz,vl,nu⟩ := lt.2
    obtain ⟨m,lm⟩ := au.2.1 _ (fz.1 _ lz)
    exact ⟨m,(perm _ _ lm).mp lz,(transport h au vw lm).mp vl,
      fun e => nu ((transport h au uv lm).mpr e)⟩

lemma rigid_marked (h : Models s) (ag : Automorphisms s W E G A)
    (fz : Tower.Fin s W Z) (tz : Tower.Sub s T Z) (mk : Marked s E T Z)
    (hg : s.mem g G) (car : Carries s W A g Z Z) : Fixes s g T := by
  intro x xt
  have au := (ag.1 _).mp hg
  have perm (u v) (uv : Graph s g u v) : s.mem u Z ↔ s.mem v Z := by
    obtain ⟨uw,vw,_⟩ := au.entry h uv
    exact car _ _ uw vw ((ag.2 _ _ _).mpr ⟨hg,uv⟩)
  have xz := tz _ xt
  obtain ⟨y,xy⟩ := au.2.1 _ (fz.1 _ xz)
  have yz := (perm _ _ xy).mp xz
  obtain ⟨u,uz,xu⟩ := (mk.1 _ xz).mpr xt
  obtain ⟨v,uv⟩ := au.2.1 _ (fz.1 _ uz)
  have yt := (mk.1 _ yz).mp ⟨v,(perm _ _ uv).mp uz,(transport h au xy uv).mp xu⟩
  by_cases eq : x = y
  · exact eq.symm ▸ xy
  rcases mk.2 _ _ xt yt (au.entry h xy).2.2 eq with lt|gt
  · exact (no_increase h fz au perm xz xy lt).elim
  obtain ⟨i,ig,ig'⟩ := inv h ag hg
  exact (no_increase h fz ((ag.1 _).mp ig)
    (fun a b ab => (perm _ _ ((ig' _ _).mpr ab)).symm) yz ((ig' _ _).mp xy) gt).elim

lemma lock_tests {N L C R J : M} (h : Models s) (b : Built s N L C R J W E)
    (ag : Automorphisms s W E G A) (t : Tail s W U)
    (hc : HasCodes s G W A U X B) (ft : Tower.Fin s W T)
    (tu : Tower.Sub s T U) (it : Independent s E T) :
    ∃ x, s.mem x X ∧ ∀ g, s.mem g G → act s B g x x → Fixes s g T := by
  obtain ⟨Z,fz,zu,tz,mk⟩ := markers h b t ft tu it
  obtain ⟨x,hx,enc⟩ := hc Z fz zu
  exact ⟨x,hx,fun g hg a => rigid_marked h ag fz tz mk hg ((enc _ hg).mp a)⟩

end ZF.Stab
