import ZF.ConverseBase

/-! Adequacy of the first-order Horn rules over standard finite terms. -/
namespace ZF.Code
open Direct.DB
variable {M : Type} {s : Str M} (h : Free s)

include h in
theorem standard_syntax : syntaxRules s (standard s) := by
  refine ⟨⟨0,rfl⟩, ?_, ⟨.bot,rfl⟩, ?_, ?_, ?_, ?_, ⟨[],rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i ⟨j,rfl⟩
    exact ⟨j+1,rfl⟩
  · rintro i j ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.eq a b,rfl⟩
  · rintro i j ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.mem a b,rfl⟩
  · rintro p q ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.imp a b,rfl⟩
  · rintro p ⟨a,rfl⟩
    exact ⟨.ex a,rfl⟩
  · rintro p g ⟨a,rfl⟩ ⟨Γ,rfl⟩
    exact ⟨a :: Γ,rfl⟩
  · rintro p g ⟨a,rfl⟩ ⟨Γ,rfl⟩
    exact ⟨a,a :: Γ,rfl,rfl,List.mem_cons_self⟩
  · rintro p q g ⟨b,rfl⟩ ⟨a,Γ,rfl,rfl,ha⟩
    exact ⟨a,b :: Γ,rfl,rfl,List.mem_cons_of_mem _ ha⟩
  · rintro g ⟨Γ,rfl⟩
    exact ⟨[],Γ,rfl,rfl,fun _ he => by cases he⟩
  · rintro p g k ⟨a,Δ,rfl,rfl,ha⟩ ⟨Γ,Θ,rfl,e,hs⟩
    obtain rfl := h.ctx_inj e
    refine ⟨a :: Γ,Δ,rfl,rfl,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hs b hb

theorem standard_env : envRules s (standard s) := by
  refine ⟨⟨.nil,rfl⟩, ?_, ?_, ?_, ?_, ⟨.rais,rfl⟩⟩
  · rintro k m ⟨i,rfl⟩ ⟨t,rfl⟩
    exact ⟨.put i t, rfl⟩
  · rintro m ⟨t,rfl⟩
    exact ⟨.lift t,rfl⟩
  · rintro i ⟨a,rfl⟩
    exact ⟨.inst a,rfl⟩
  · rintro i ⟨a,rfl⟩
    exact ⟨.delt a,rfl⟩

theorem standard_map : mapRules s (standard s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro i ⟨a,rfl⟩
    exact ⟨.nil,a,rfl,rfl,rfl⟩
  · rintro k m ⟨a,rfl⟩ ⟨t,rfl⟩
    exact ⟨.put a t,0,rfl,rfl,rfl⟩
  · rintro k m i j ⟨b,rfl⟩ ⟨t,a,rfl,rfl,rfl⟩
    exact ⟨.put b t,a+1,rfl,rfl,rfl⟩
  · rintro m ⟨t,rfl⟩
    exact ⟨.lift t,0,rfl,rfl,rfl⟩
  · rintro m i j ⟨t,a,rfl,rfl,rfl⟩
    exact ⟨.lift t,a+1,rfl,rfl,rfl⟩
  · rintro i ⟨a,rfl⟩
    exact ⟨.inst a,0,rfl,rfl,rfl⟩
  · rintro i j ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.inst a,b+1,rfl,rfl,rfl⟩
  · rintro i ⟨a,rfl⟩
    refine ⟨.delt a,a,rfl,rfl,?_⟩
    simp only [EnvTree.run, ite_true]
    rfl
  · rintro i j ⟨a,rfl⟩ ⟨b,rfl⟩ hne
    refine ⟨.delt a,b,rfl,rfl,?_⟩
    have ne : b ≠ a := fun e => hne (congrArg _ e)
    simp only [EnvTree.run, ite_eq_right ne]
    rfl
  · rintro j ⟨b,rfl⟩
    exact ⟨.rais,b,rfl,rfl,rfl⟩

include h in
theorem standard_rename : renameRules s (standard s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro m ⟨t,rfl⟩
    exact ⟨t,.bot,rfl,rfl,rfl⟩
  · rintro m i j a b ⟨t,I,rfl,rfl,rfl⟩ ⟨u,J,e,rfl,rfl⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.eq I J,rfl,rfl,rfl⟩
  · rintro m i j a b ⟨t,I,rfl,rfl,rfl⟩ ⟨u,J,e,rfl,rfl⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.mem I J,rfl,rfl,rfl⟩
  · rintro m p q a b ⟨t,P,rfl,rfl,rfl⟩ ⟨u,Q,e,rfl,rfl⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.imp P Q,rfl,rfl,rfl⟩
  · rintro m p q ⟨u,P,e,rfl,rfl⟩
    obtain ⟨t,rfl,rfl⟩ := h.lift_view e
    exact ⟨t,.ex P,rfl,rfl,rfl⟩
  · rintro m ⟨t,rfl⟩
    exact ⟨t,[],rfl,rfl,rfl⟩
  · rintro m p q g k ⟨t,P,rfl,rfl,rfl⟩ ⟨u,Γ,e,rfl,rfl⟩
    obtain rfl := h.env_inj e
    exact ⟨t,P :: Γ,rfl,rfl,rfl⟩
  · rintro m ⟨t,rfl⟩
    exact ⟨t,.bot,rfl,rfl,trivial⟩
  · rintro m i j a ⟨t,I,rfl,rfl,rfl⟩ ⟨u,J,e,rfl,E⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.eq I J,rfl,rfl,h.num_inj E⟩
  · rintro m i j a ⟨t,I,rfl,rfl,rfl⟩ ⟨u,J,e,rfl,E⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.mem I J,rfl,rfl,h.num_inj (show numCode s (t.run J) =
      numCode s (t.run I + 1) from E.symm)⟩
  · rintro m p q ⟨t,P,rfl,rfl,a⟩ ⟨u,Q,e,rfl,b⟩
    obtain rfl := h.env_inj e
    exact ⟨t,.imp P Q,rfl,rfl,And.intro a b⟩
  · rintro m p k ⟨a,rfl⟩ ⟨u,P,e,rfl,hp⟩
    obtain ⟨i,t,rfl,E,rfl⟩ := h.put_view e
    exact ⟨t,.ex P,rfl,rfl,Exists.intro i hp⟩

include h in
theorem standard_proof : proofRules s (standard s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro p g ⟨P,Γ,rfl,rfl,hp⟩
    exact ⟨Γ,P,rfl,rfl,Derives.hyp hp⟩
  · rintro g k p ⟨Γ,Δ,rfl,rfl,hs⟩ ⟨Θ,P,e,rfl,hp⟩
    obtain rfl := h.ctx_inj e
    exact ⟨Δ,P,rfl,rfl,Derives.weak hs hp⟩
  · rintro m g k p q ⟨Γ,P,rfl,rfl,hp⟩ ⟨t,Δ,rfl,e,rfl⟩ ⟨u,Q,a,b,rfl⟩
    obtain rfl := h.ctx_inj e
    obtain rfl := h.env_inj a
    obtain rfl := h.fm_inj b
    exact ⟨_,_,rfl,rfl,Derives.subst t.run hp⟩
  · rintro g p q ⟨Γ,P,rfl,rfl,hp⟩ ⟨Δ,Q,e,rfl,hq⟩
    have E : ctxCode s (P :: Γ) = ctxCode s Δ := e
    obtain rfl := h.ctx_inj E
    exact ⟨Γ,Q,rfl,rfl,Derives.cut hp hq⟩
  · rintro g p ⟨P,rfl⟩ ⟨Γ,Q,rfl,e,hq⟩
    have E : Q = .bot := h.fm_inj (show fmCode s Q = fmCode s .bot from e.symm)
    subst Q
    exact ⟨Γ,P,rfl,rfl,Derives.absurd hq⟩
  · rintro g p ⟨Γ,Q,e,f,hq⟩
    have E : Q = .bot := h.fm_inj (show fmCode s Q = fmCode s .bot from f.symm)
    subst Q
    obtain ⟨A,Δ,rfl,a,rfl⟩ := h.cons_view e
    obtain ⟨P,B,rfl,rfl,b⟩ := h.imp_view a
    have F : B = .bot := h.fm_inj (show fmCode s B = fmCode s .bot from b.symm)
    subst B
    exact ⟨Δ,P,rfl,rfl,Derives.raa hq⟩
  · rintro g p q ⟨Γ,Q,e,rfl,hq⟩
    obtain ⟨P,Δ,rfl,rfl,rfl⟩ := h.cons_view e
    exact ⟨Δ,.imp P Q,rfl,rfl,Derives.impI hq⟩
  · rintro g p q ⟨Γ,A,rfl,e,ha⟩ ⟨Δ,B,f,b,hb⟩
    obtain rfl := h.ctx_inj f
    obtain ⟨P,Q,rfl,rfl,rfl⟩ := h.imp_view e
    obtain rfl := h.fm_inj b
    exact ⟨Γ,Q,rfl,rfl,Derives.impE ha hb⟩
  · rintro g p i a ⟨I,rfl⟩ ⟨t,P,e,rfl,rfl⟩ ⟨Γ,Q,rfl,f,hq⟩
    have E : t = .inst I := h.env_inj
      (show envCode s t = envCode s (.inst I) from e.symm)
    subst t
    obtain rfl := h.fm_inj f
    exact ⟨Γ,.ex P,rfl,rfl,Derives.exI I hq⟩
  · rintro g k p q b ⟨Γ,A,rfl,e,ha⟩ ⟨t,Δ,f,x,rfl⟩ ⟨u,Q,y,rfl,rfl⟩ ⟨Θ,B,z,w,hb⟩
    have E : t = .rais := h.env_inj (show envCode s t = envCode s .rais from f.symm)
    have F : u = .rais := h.env_inj (show envCode s u = envCode s .rais from y.symm)
    subst t u
    obtain rfl := h.ctx_inj x
    obtain ⟨P,rfl,rfl⟩ := h.ex_view e
    have G : Θ = P :: Γ.map Formula.raise := h.ctx_inj
      (show ctxCode s Θ = ctxCode s (P :: Γ.map Formula.raise) from z.symm)
    subst Θ
    obtain rfl := h.fm_inj w
    exact ⟨Γ,Q,rfl,rfl,Derives.exE ha hb⟩
  · rintro g i ⟨Γ,rfl⟩ ⟨a,rfl⟩
    exact ⟨Γ,.eq a a,rfl,rfl,Derives.refl a⟩
  · rintro g i j p a b ⟨Γ,A,rfl,e,ha⟩ ⟨t,P,f,rfl,rfl⟩ ⟨u,Q,x,y,rfl⟩ ⟨Δ,B,z,w,hb⟩
    obtain rfl := h.ctx_inj z
    obtain rfl := h.fm_inj y
    obtain ⟨I,J,rfl,rfl,rfl⟩ := h.eq_view e
    have E : t = .inst I := h.env_inj
      (show envCode s t = envCode s (.inst I) from f.symm)
    have F : u = .inst J := h.env_inj
      (show envCode s u = envCode s (.inst J) from x.symm)
    subst t u
    obtain rfl := h.fm_inj w
    exact ⟨Γ,P.inst J,rfl,rfl,Derives.replace P ha hb⟩
  · rintro g ⟨Γ,rfl⟩
    exact ⟨Γ,Formula.extAxiom,rfl,rfl,Derives.ext⟩
  · rintro g m p i q ⟨Γ,rfl⟩ ⟨I,rfl⟩ ⟨t,P,rfl,rfl,hp⟩ ⟨u,Q,e,f,rfl⟩
    obtain rfl := h.fm_inj f
    have E : u = .delt I := h.env_inj
      (show envCode s u = envCode s (.delt I) from e.symm)
    subst u
    exact ⟨Γ,P.compAxiom I,rfl,rfl,Derives.comp P I ⟨t.run,hp⟩⟩

include h

theorem standard_closed : Closed s (standard s) :=
  ⟨standard_syntax h,standard_env,standard_map,standard_rename h,standard_proof h⟩

theorem standard_refutation_iff :
    (standard s).pr (o s) (o s) ↔ Derives [] .bot := by
  constructor
  · rintro ⟨Γ,P,e,f,hp⟩
    have G : Γ = [] := h.ctx_inj (show ctxCode s Γ = ctxCode s [] from e.symm)
    have F : P = .bot := h.fm_inj (show fmCode s P = fmCode s .bot from f.symm)
    subst Γ P
    exact hp
  · exact fun d => ⟨[],.bot,rfl,rfl,d⟩

theorem standard_avoids_false (hn : ¬ Derives [] .bot) :
    ∃ d : Data M, Closed s d ∧ ¬ d.pr (o s) (o s) :=
  ⟨standard s,standard_closed h,fun e => hn ((standard_refutation_iff h).mp e)⟩

/-- Representation of the external standard facts is an explicit hypothesis.
    In particular this is not asserted for arbitrary nonstandard models of ZFC. -/
theorem conNF_of_standard_set (hn : ¬ Derives [] .bot)
    (repr : ∃ b, store s b = standard s) : ConNF s := by
  obtain ⟨b,e⟩ := repr
  exact ⟨b,e.symm ▸ standard_closed h,
    fun a => hn ((standard_refutation_iff h).mp (e ▸ a))⟩

end ZF.Code
