import ZF.BethModel
import ZF.Cardinal

/-!
One transitive envelope of K contains every carrier appearing at every
stage in its towers. Clean bijections from W have graphs in a single
power set. Restricting the selected coordinates to that bound preserves
the chosen bijection on each eligible carrier.
-/
namespace ZF.Beth
open Stage
variable {M : Type} {s : Str M} {N L W G A S K T U V X Y f B i : M}

theorem tr_pair (h : Models s) (tr : Tr s T) (xy : s.mem (s.pair X Y) T) :
    s.mem X T ∧ s.mem Y T := by
  obtain ⟨p,hp⟩ := h.pairing X Y
  have pt := tr _ _ xy ((h.kap _ _ _).mpr (.inr hp))
  exact ⟨tr _ _ pt ((hp _).mpr (.inl rfl)),tr _ _ pt ((hp _).mpr (.inr rfl))⟩

theorem tr_carrier (h : Models s) (tr : Tr s T) (kt : s.mem K T)
    (xf : Graph s K X f) (v : Tower.value s f i Y B) : s.mem Y T := by
  have ft := (tr_pair h tr (tr _ _ kt xf)).2
  have yt := (tr_pair h tr (tr _ _ ft v)).2
  exact (tr_pair h tr yt).1

theorem restrictSelected (h : Models s) (cl : Closed s L) (ws : s.mem W L)
    (ts : s.mem T L) (tr : Tr s T) (U : M) :
    ∃ V, s.mem V L ∧ ∀ Y, s.mem Y T → Tower.Selected s W U Y → Tower.Selected s W V Y := by
  obtain ⟨R,rs,box⟩ := cl.box h ws ts
  obtain ⟨P,ps,pow⟩ := cl.power rs
  obtain ⟨Q,qs,bound⟩ := cl.box h ts ps
  obtain ⟨V,hv⟩ : ∃ V, ∀ t, s.mem t V ↔ s.mem t Q ∧ s.mem t U := by separate_fo h
  refine ⟨V,cl.sub qs (fun _ e => ((hv _).mp e).1),?_⟩
  rintro Y hy ⟨p,cp,uniq⟩
  have pp : s.mem p P := by
    apply (pow _).mpr
    intro t ht
    obtain ⟨x,y,rfl,hx,hy'⟩ := cp.2 _ ht
    exact box _ _ hx (tr _ _ hy hy')
  exact ⟨p,cp,fun q => (hv _).trans
    ⟨fun e => (uniq _).mp e.2,by rintro rfl; exact ⟨bound _ _ hy pp,(uniq _).mpr rfl⟩⟩⟩

theorem commonRanks (h : Models s) (cl : Closed s L) (ws : s.mem W L)
    (ks : s.mem K L) (prof : Tower.Profiles s N W G A S K) :
    ∃ U, s.mem U L ∧ Tower.CommonRanks s N W G A S K U := by
  obtain ⟨U,common⟩ := Tower.commonRanks h _ _ _ _ _ _ prof
  obtain ⟨T,ts,tr,kt,_⟩ := cl.hull ks ks
  obtain ⟨V,vs,keep⟩ := restrictSelected h cl ws ts tr U
  refine ⟨V,vs,?_⟩
  intro P hp
  obtain ⟨X,f,reg,xf,it,sx,eq,_⟩ := common P hp
  have xt := (tr_pair h tr (tr _ _ kt xf)).1
  have rank (n) (hn : Num s n) (Y B) (v : Tower.value s f n Y B) :
      Tower.Selected s W V Y ↔ Tower.Embeds s Y W :=
    ⟨Tower.Select.selected_upper h,fun emb =>
      keep Y (tr_carrier h tr kt xf v) ((eq _ hn _ _ v).mpr emb)⟩
  exact ⟨X,f,reg,xf,it,keep _ xt sx,rank,
    fun all n hn Y B v => (rank n hn Y B v).mp (all n hn Y B v),
    fun up n hn Y B v => (rank n hn Y B v).mpr (up n hn Y B v)⟩

end ZF.Beth
