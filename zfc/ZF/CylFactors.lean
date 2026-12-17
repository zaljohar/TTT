import ZF.CylWorld
namespace ZF.Cyl
open Stage Ultra Product Code TreeRec
variable {M : Type} {s : Str M} {N Z I G U S D T H b X E V : M}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def FactorDomain (s : Str M) (N Z I T X E V : M) :=
  ∀ z, s.mem z V → ∃ i, s.mem i I ∧
    ∃ t B, z = s.pair i B ∧ Graph s T i t ∧ Table s N Z X E t B

theorem factor_table_exact (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (tt : FunctionOn s I T) (X E : M) :
    ∃ V, FactorDomain s N Z I T X E V ∧ FunctionOn s I V ∧ ∀ i t B, s.mem i I → Graph s T i t → Graph s V i B →
      Table s N Z X E t B := by
  obtain ⟨V,hv⟩ : ∃ V, ∀ z, s.mem z V ↔ ∃ i, s.mem i I ∧
      ∃ t B, z = s.pair i B ∧ Graph s T i t ∧ Table s N Z X E t B := by
    replace_fo h
    intro i hi
    obtain ⟨t,it⟩ := tt.1 i hi
    obtain ⟨B,tb⟩ := table h onat iz sy X E t
    refine ⟨s.pair i B,⟨t,B,rfl,it,tb⟩,?_⟩
    rintro z ⟨v,C,rfl,iv,vc⟩
    obtain rfl := tt.2 _ _ _ hi it iv
    exact congrArg (s.pair i) (h.ext fun a => (vc a).trans (tb a).symm)
  have det (i t B) (hi : s.mem i I) (it : Graph s T i t) (ib : Graph s V i B) :
      Table s N Z X E t B := by
    obtain ⟨j,_,v,C,e,jv,vc⟩ := (hv _).mp ib
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain rfl := tt.2 _ _ _ hi it jv
    exact vc
  refine ⟨V,fun z hz => (hv z).mp hz,⟨?_,?_⟩,det⟩
  · intro i hi
    obtain ⟨t,it⟩ := tt.1 i hi
    obtain ⟨B,tb⟩ := table h onat iz sy X E t
    exact ⟨B,(hv _).mpr ⟨i,hi,t,B,rfl,it,tb⟩⟩
  · intro i B C hi ib ic
    obtain ⟨t,it⟩ := tt.1 i hi
    exact h.ext fun a => (det _ _ _ hi it ib a).trans (det _ _ _ hi it ic a).symm

theorem factor_table (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (tt : FunctionOn s I T) (X E : M) :
    ∃ V, FunctionOn s I V ∧ ∀ i t B, s.mem i I → Graph s T i t → Graph s V i B →
      Table s N Z X E t B := by
  obtain ⟨V,_,rest⟩ := factor_table_exact h onat iz sy tt X E
  exact ⟨V,rest⟩

theorem local_label (sys : System s N I G U S D T) (onat : Omega s N)
    (iz : Ranks.Iso s b Z) {k : M} (nk : (store s b).num k) :
    ∃ J, s.mem J G ∧ ∀ i j f g a, s.mem i I → s.mem j I → Graph s J i j →
      Graph s T i f → Graph s T j g → ValueAt s N Z f k a → ValueAt s N Z g k a := by
  obtain ⟨n,nn,nk'⟩ := iz.2.2.1 k nk
  obtain ⟨J,hJ,hj⟩ := sys.2.2.2.2.2.2.2.2.2 n ((onat _).mpr nn)
  refine ⟨J,hJ,?_⟩
  rintro i j f g a hi hj' ij if' jg ⟨p,q,np,nq,pk,pq,qa⟩
  obtain rfl := (iz.2.2.2 _ _ _ _ nn ((onat _).mp np) nk' pk).1.mpr rfl
  exact ⟨n,q,np,nq,pk,(hj _ _ _ _ _ hi hj' ij if' jg).mp pq,qa⟩

theorem tails_label (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    {f g k a : M} (fg : Ramsey.Follows s N f g)
    (v : ValueAt s N Z g k a) : ValueAt s N Z f (su s k) a := by
  obtain ⟨n,p,nn,np,nk,q,pa⟩ := v
  obtain ⟨j,sj⟩ := h.adjoin n n
  have hn := (onat _).mp nn
  exact ⟨j,p,(onat _).mpr (succNum h hn sj),np,(iz.1.2.2.2 _ _ _ _ hn sj nk).mpr rfl,
    (fg _ _ _ nn sj).mp q,pa⟩

theorem factors_exact (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (sys : System s N I G U S D T)
    (all : EveryChain s H b X E) :
    ∃ V, FactorDomain s N Z I T X E V ∧ Factors s H b I G X V ∧ Tails s b I X V S := by
  obtain ⟨base,_,hs,_,_,_,funT,tuple,tail,_⟩ := (show System s N I G U S D T from sys)
  obtain ⟨V,fd,fv,tabs⟩ := factor_table_exact h onat iz sy funT X E
  refine ⟨V,fd,⟨fv,?_,?_⟩,?_⟩
  · intro i A hi ia
    obtain ⟨f,if'⟩ := funT.1 i hi
    have tf := tuple _ _ hi if'
    obtain ⟨r,sr,gr⟩ := encoded_selection h onat iz sy tf
    apply all r A sr
    intro k l a d x y _ _ ka ld hx hy
    exact (tabs _ _ _ hi if' ia).edge h onat iz tf ((gr _ _).mp ka) ((gr _ _).mp ld) hx hy
  · intro k l nk nl
    obtain ⟨J,hJ,kj⟩ := local_label sys onat iz nk
    obtain ⟨K,hK,lk⟩ := local_label sys onat iz nl
    obtain ⟨L,hL,sj,sk⟩ := base.2 _ _ hJ hK
    refine ⟨L,hL,?_⟩
    intro i j A B x y hi hj ij ia jb hx hy
    obtain ⟨f,if'⟩ := funT.1 i hi
    obtain ⟨g,jg⟩ := funT.1 j hj
    have tf := tuple _ _ hi if'
    obtain ⟨a,ka⟩ := value_exists h onat iz tf nk
    obtain ⟨d,ld⟩ := value_exists h onat iz tf nl
    have ga := kj _ _ _ _ _ hi hj (sj _ ij) if' jg ka
    have gd := lk _ _ _ _ _ hi hj (sk _ ij) if' jg ld
    exact ((tabs _ _ _ hi if' ia).edge h onat iz tf ka ld hx hy).trans
      ((tabs _ _ _ hj jg jb).edge h onat iz (tuple _ _ hj jg) ga gd hx hy).symm
  · intro i j A B k l x y hi ij ia jb nk nl hx hy
    have hj := (hs.1.entry h ij).2
    obtain ⟨f,if'⟩ := funT.1 i hi
    obtain ⟨g,jg⟩ := funT.1 j hj
    have tg := tuple _ _ hj jg
    have fg := tail _ _ _ _ hi ij if' jg
    obtain ⟨a,ka⟩ := value_exists h onat iz tg nk
    obtain ⟨d,ld⟩ := value_exists h onat iz tg nl
    exact ((tabs _ _ _ hi if' ia).edge h onat iz (tuple _ _ hi if')
      (tails_label h onat iz fg ka) (tails_label h onat iz fg ld) hx hy).trans
      ((tabs _ _ _ hj jg jb).edge h onat iz tg ka ld hx hy).symm

theorem factors (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (sys : System s N I G U S D T)
    (all : EveryChain s H b X E) :
    ∃ V, Factors s H b I G X V ∧ Tails s b I X V S := by
  obtain ⟨V,_,rest⟩ := factors_exact h onat iz sy sys all
  exact ⟨V,rest⟩
end ZF.Cyl
