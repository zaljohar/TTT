import ZF.BethAssembly
import ZF.BethStrict

/-!
# Internal size theorem and bounded consistency derivation

All parameters are chosen in the one ambient first-order ZFC structure.
The block need not itself satisfy ZFC. It bounds the witnesses, including
the model with its truth data and the least database of NF derivations.
-/
namespace ZF.Beth
open Code
variable {M : Type} (s : Str M)

def SmallDatabase (L H : M) :=
  ∃ d, s.mem d L ∧ Code.Closed s (store s d) ∧ ¬ (store s d).pr (o s) (o s) ∧
  (∀ z, Code.Closed s (store s z) → ∀ t, s.mem t d → s.mem t z) ∧
  (∀ t, s.mem t d ↔ s.mem t H ∧ Code.Finite.Reach s H t)

/-- The final block contains both sides of the construction, the
transfer data and an internally sound NF model. -/
def WithinFour :=
  ∃ N B C D L H b f W E Q, Four s N B C D L ∧
    (∀ x, s.mem x L → Hereditary s D x ∧ ZF.Beth.H s L x) ∧ SmallAssembly s L N H b f W E ∧
    (∃ I G U S A T V F p R r, InBlock s L I G U S A T V F Q p R r ∧
      StreamData s N H b W I G U S A T V F Q p R r) ∧
    BoundedModel s L H b Q ∧ SmallDatabase s L H

variable {s} {H L b Q : M}

theorem database (h : Models s) (cl : Closed s L) (hs : s.mem H L)
    (good : TreeRec.Good s H) (hm : BoundedModel s L H b Q) : SmallDatabase s L H := by
  have dom : Code.Finite.Domain s H :=
    ⟨good.1,fun x y => ⟨good.2.2.1 x y,fun e => good.2.1 x y e.1 e.2⟩,good.2.2.2⟩
  obtain ⟨d,closed,min,spec⟩ := Code.Finite.least h dom
  obtain ⟨z,cz,nz⟩ := hm.consistency h
  exact ⟨d,cl.sub hs (fun t e => ((spec t).mp e).1),closed,
    fun e => nz (min z cz _ e),min,spec⟩

theorem within_four (h : Models s) : WithinFour s := by
  obtain ⟨N,B,C,D,L,H,b,f,W,E,four,a⟩ := smallAssembly h
  have cl := (four.closures h).2.2.2
  have a₀ := a
  obtain ⟨ns,hs,_,_,ws,_,good,can,_,ne,_,chains,_⟩ := a
  obtain ⟨I,G,U,S,A,T,V,F,Q,p,R,r,small,data⟩ :=
    streamBound h cl ns hs ws four.1 good can ne chains
  have sm₀ := small
  have dt₀ := data
  obtain ⟨_,_,_,_,_,_,_,_,qs,_⟩ := small
  obtain ⟨_,_,_,_,_,_,_,_,_,live,perm,law,req⟩ := data
  have hm := smallModel h cl hs qs good can live perm law req
  exact ⟨N,B,C,D,L,H,b,f,W,E,Q,four,fun _ hx => ⟨four.hered h hx,four.strict h (four.hered h hx)⟩,a₀,
    ⟨I,G,U,S,A,T,V,F,p,R,r,sm₀,dt₀⟩,hm,database h cl hs good hm⟩

theorem WithinFour.model (w : WithinFour s) (h : Models s) : HasHereditaryModel s := by
  obtain ⟨N,B,C,D,L,H,b,_,_,_,Q,four,_,_,_,hm,_⟩ := w
  exact ⟨N,B,C,D,L,H,b,Q,four,hm.hereditary h four⟩

theorem WithinFour.consistency (w : WithinFour s) : ConNF s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_,closed,ne,_⟩ := w
  exact ⟨d,closed,ne⟩

end ZF.Beth
