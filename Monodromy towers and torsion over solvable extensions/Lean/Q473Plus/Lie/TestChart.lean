import Q473Plus.Lie.RawTree
import Q473Plus.Lie.Packet
import Q473Plus.Lie.RawForm
namespace Q473Plus.Lie.Greenberg.RawOps
open Polynomial
variable {A U V : Type} [CommRing A] [Nontrivial A] [DecidableEq A] [DecidableEq A[X]]
    {n m : ℕ}

def testChart (o : RawOps V) (x : V) (lift : U → V)
    (a : Fin m → Option (Fin n) → Option (Fin n) → U)
    (F : List U) (q : U) (d : Packet U V n m) : Bool :=
  let M := o.makeMonic x lift (d.1 :: d.2.1)
  (List.ofFn (id : Fin m → Fin m)).all fun t =>
    o.eqB (o.run (M :: F.map lift) (d.2.2.2 t))
      (rawForm o.zero o.add o.mul lift (List.ofFn id) (a t) (lift q) d.2.2.1)

theorem testChart_spec {e : U → A} {g : V → A[X]} {o : RawOps V}
    (h : o.Models g) {x : V} (hx : g x = X) {lift : U → V}
    (hc : ∀ a, g (lift a) = C (e a))
    (a : Fin m → Option (Fin n) → Option (Fin n) → U)
    (F : List U) (q : U) (d : Packet U V n m) :
    o.testChart x lift a F q d = true ↔
      chartTest (fun t i j => e (a t i j)) (inputs e F) (e q) (packet e g d) = true := by
  have hm := (MonicSyntax.iff_monic (MonicSyntax.poly (e d.1 :: d.2.1.map e))).mp
    ⟨_,_,rfl⟩
  have ev (t : Fin m) := rawForm_fin o.zero o.add o.mul lift (a t) (lift q)
    d.2.2.1 e C g h.zero h.add h.mul hc
  simp only [testChart,List.all_eq_true,h.eqB,run_spec o h,lifted_inputs hc,
    makeMonic_spec h hx hc,List.map_cons,ev,hc,chartTest_iff,packet,
    Function.comp_apply,hm.1.leadingCoeff,hm.2,true_and]
  simp [List.mem_ofFn]

end Q473Plus.Lie.Greenberg.RawOps

