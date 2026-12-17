import ZF.StabCopies

/-! Removing one orbit while retaining all the tags of an infinite
pairable carrier. Pairing gives two disjoint tagged copies, at least one
of which avoids the distinguished orbit. -/
namespace ZF.Stab
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Tagged (K p f a x U : M) :=
  ∃ z, s.mem z K ∧ act s p a x z ∧ Graph s f z U

def DirectImage (D f U V : M) :=
  ∀ y, s.mem y V ↔ s.mem y D ∧ ∃ x, s.mem x U ∧ Graph s f x y

variable {s} {K D D' O P T : M}

lemma remove_one (h : Models s) (pk : Pairable s K) (kd : Embeds s K D)
    (od : s.mem O D) (del : Delete s D O D') : Embeds s K D' := by
  obtain ⟨⟨a,b,ak,bk,ne⟩,p,pm⟩ := pk
  obtain ⟨f,tot,inj⟩ := kd
  have distinct (c d x y U) (ck : s.mem c K) (dk : s.mem d K)
      (xk : s.mem x K) (yk : s.mem y K) (ud : s.mem U D)
      (cx : Tagged s K p f c x U) (dy : Tagged s K p f d y U) : c = d ∧ x = y := by
    obtain ⟨u,uk,cu,fu⟩ := cx
    obtain ⟨v,vk,dv,fv⟩ := dy
    obtain rfl := (inj _ _ _ _ uk vk ud ud fu fv).mpr rfl
    exact pm.2 _ _ _ _ _ ck xk dk yk uk cu dv
  have avoid : ∃ c, s.mem c K ∧ ∀ x, s.mem x K → ¬Tagged s K p f c x O := by
    by_cases hit : ∃ x, s.mem x K ∧ Tagged s K p f a x O
    · obtain ⟨x,xk,cx⟩ := hit
      exact ⟨b,bk,fun y yk dy => ne (distinct _ _ _ _ _ ak bk xk yk od cx dy).1⟩
    · exact ⟨a,ak,fun x xk cx => hit ⟨x,xk,cx⟩⟩
  obtain ⟨c,ck,av⟩ := avoid
  obtain ⟨R,hr⟩ := TreeRec.pairBox h K D'
  obtain ⟨j,hj⟩ : ∃ j, ∀ z, s.mem z j ↔ s.mem z R ∧
    ∃ x U, z = s.pair x U ∧ Tagged s K p f c x U := by separate_fo h
  have tag (x U) (e : Graph s j x U) : Tagged s K p f c x U := by
    obtain ⟨_,x',U',eq,t⟩ := (hj _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact t
  apply tags_embed h (f := j)
  · intro x xk
    obtain ⟨z,zk,cz⟩ := pm.1 _ _ ck xk
    obtain ⟨U,ud,fu⟩ := tot _ zk
    have e : Tagged s K p f c x U := ⟨z,zk,cz,fu⟩
    have ud' := (del _).mpr ⟨ud,fun eq => av _ xk (eq ▸ e)⟩
    exact ⟨U,ud',(hj _).mpr ⟨hr _ _ xk ud',x,U,rfl,e⟩⟩
  · intro x y U xk yk ud e d
    exact (distinct _ _ _ _ _ ck ck xk yk ((del _).mp ud).1 (tag _ _ e) (tag _ _ d)).2

lemma power_embed (h : Models s) (kd : Embeds s K D) (pk : Pow s K P)
    (td : Pow s D T) : Embeds s P T := by
  obtain ⟨f,tot,inj⟩ := kd
  obtain ⟨R,hr⟩ := TreeRec.pairBox h P T
  obtain ⟨j,hj⟩ : ∃ j, ∀ z, s.mem z j ↔ s.mem z R ∧
    ∃ U V, z = s.pair U V ∧ DirectImage s D f U V := by separate_fo h
  have img (U V) (e : Graph s j U V) : DirectImage s D f U V := by
    obtain ⟨_,U',V',eq,d⟩ := (hj _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact d
  apply tags_embed h (f := j)
  · intro U up
    obtain ⟨V,im⟩ : ∃ V, DirectImage s D f U V := by unfold DirectImage; separate_fo h
    have vt := (td _).mpr (fun _ e => ((im _).mp e).1)
    exact ⟨V,vt,(hj _).mpr ⟨hr _ _ up vt,U,V,rfl,im⟩⟩
  · intro U W V up wp _ uv wv
    have le (X Y) (xp : s.mem X P) (yp : s.mem Y P)
        (xv : Graph s j X V) (yv : Graph s j Y V) : Sub s X Y := by
      intro x xx
      have xk := (pk _).mp xp x xx
      obtain ⟨z,zd,xz⟩ := tot _ xk
      obtain ⟨_,y,yy,yz⟩ := (img _ _ yv z).mp ((img _ _ xv z).mpr ⟨zd,x,xx,xz⟩)
      obtain rfl := (inj _ _ _ _ xk ((pk _).mp yp y yy) zd zd xz yz).mpr rfl
      exact yy
    exact h.ext fun _ => ⟨le _ _ up wp uv wv _,le _ _ wp up wv uv _⟩

theorem lower {G X B Y C S E H L : M} (h : Models s)
    (laws : Synchronous s G X B Y C) (ng : ∃ g, s.mem g G) (nx : Next s G S X B Y C)
    (cd : Classes s G X B D) (ce : Classes s G Y C E)
    (sh : Sub s H G) (ex : Exact s G X B Y C H) (cl : ClassSet s G C E H L)
    (pair : Pairable s K) (kd : Embeds s K D) (pow : Pow s K P) : Embeds s P L := by
  obtain ⟨O,D',T,od,del,td,tl⟩ := copies h laws ng nx cd ce sh ex cl
  exact embeds_trans h (power_embed h (remove_one h pair kd od del) pow td) tl

end ZF.Stab
