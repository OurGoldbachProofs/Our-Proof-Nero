import Q473Plus.Exact.FormalHigh
import Q473Plus.Exact.FormalProducts
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] 

def reverseSign : DynkinLetter → DynkinLetter
  | .first => .negFirst
  | .second => .negSecond
  | .negFirst => .first
  | .negSecond => .second

def signedTerm {n : ℕ} (t : DynkinTerm n) (negative : Bool) : DynkinTerm n :=
  if negative then {t with u := reverseSign t.u} else t

theorem signed_value {n : ℕ} (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (t : DynkinTerm n) (negative : Bool) (x y : A) :
    (signedTerm t negative).value B x y = if negative then -t.value B x y else t.value B x y := by
  cases negative
  · rfl
  have e : (reverseSign t.u).eval x y = -t.u.eval x y := by
    cases t.u <;> simp [reverseSign,DynkinLetter.eval]
  have neg (l : List A) : nested B (-(t.u.eval x y)) (t.v.eval x y) l =
      -nested B (t.u.eval x y) (t.v.eval x y) l := by
    induction l with
    | nil => simp [nested]
    | cons a l ih => rw [nested,ih,map_neg,nested]
  simp only [signedTerm,ite_true,DynkinTerm.value,DynkinTerm.denominator,e,neg,smul_neg]

theorem high_dynkin [CompleteSpace A] (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (prod : highWords B (fun x y => orderedConvolution (expCoeffs p x) (expCoeffs p y)))
    (comm : highWords B (fun x y => orderedConvolution (orderedConvolution
      (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
      (expCoeffs p (-y)))) : formalDynkin hr B :=
  formalProducts hr B (highProduct B prod) (highComm B comm)
end Q473Plus.Exact
