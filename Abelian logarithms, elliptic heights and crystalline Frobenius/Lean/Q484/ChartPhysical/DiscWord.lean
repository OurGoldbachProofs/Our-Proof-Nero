import Q484.Main.JetDiscMultiplicative
import Q484.ReceivingFull.TrueBlock

namespace Q484.ChartPhysical
open Q484.Criterion Q484.Local Q484.Smooth Q484.Readout Q484.ReceivingFull
open NumberField IsDedekindDomain MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem discWordTrue {X V F A B : Type} [Field F] {k : ℕ} (m : ℕ)
    (raw : BoundedAlphabet (A × B) k m → Matrix X X (MvPolynomial V F))
    (u : BoundedAlphabet (A × B) k m) :
    boundedExtension m (fun _ : Unit => raw) () (trueIndex u) = raw u :=
  boundedExtension_apply m (fun _ : Unit => raw) () u.1.1 u.2.val u.1.2 u.2.property

#print axioms discWordTrue
end Q484.ChartPhysical
