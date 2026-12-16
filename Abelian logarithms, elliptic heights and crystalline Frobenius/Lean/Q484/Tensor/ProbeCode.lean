import Q484.Tensor.ProbeSmallSystem
import Q484.Spectral.FlatPlaneLaws

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

abbrev ProbeCode (Δ : Set (ℝ × ℝ) → ℝ) :=
  ∀ (n : ℕ) (x : Fin n → ℝ × ℝ), Function.Injective x → 0 < Δ (Set.range x) →
    ∀ d : Fin n → ℕ, ((∀ i, Fin (d i)) → ℂ) → ℝ

variable {δ : Set (ℝ × ℝ) → ℝ}

def probeEncode (F : FlatCost (finiteHullExtension δ)) : ProbeCode (finiteHullExtension δ) :=
  fun n x hx ap d => (F.plane.atSites (Fin n) x hx ap).value (fun i => Fin (d i))

private theorem placed_of_all_values {I S : Type} [Fintype I] [Fintype S]
    (Q H : OrdinarySystem S)
    (h : ∀ (d : S → Type) [∀ i, Fintype (d i)] (V : (∀ i,d i) → ℂ),
      Q.value d V = H.value d V)
    (e : I → S) (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i,D i) → ℂ) :
    Q.placed e D V = H.placed e D V := by
  unfold OrdinarySystem.placed
  exact h _ _

theorem probeCodePrice (F G : FlatCost (finiteHullExtension δ))
    (he : probeEncode F = probeEncode G) (S : Type) [Fintype S] (x : S → ℝ × ℝ)
    (hx : Function.Injective x) (ap : 0 < finiteHullExtension δ (Set.range x))
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (hv : V ≠ 0) :
    F.cost S x D V = G.cost S x D V := by
  let e := Fintype.equivFin S
  let p := x ∘ e.symm
  have hp : Function.Injective p := hx.comp e.symm.injective
  have ha : 0 < finiteHullExtension δ (Set.range p) := by
    rwa [show Set.range p = Set.range x from e.symm.surjective.range_comp x]
  have h := probeSmallSystem (F.plane.atSites _ p hp ha) (G.plane.atSites _ p hp ha)
    (fun d W => congrArg (fun c : ProbeCode (finiteHullExtension δ) =>
      c _ p hp ha d W) he)
  have hq : (F.plane.atSites _ p hp ha).placed e D V =
      (G.plane.atSites _ p hp ha).placed e D V := by
    exact placed_of_all_values _ _ h e D V
  have hf := (F.atNormal p hp ha).placed e D V hv
  have hg := (G.atNormal p hp ha).placed e D V hv
  rw [hq] at hf
  simpa only [p, Function.comp_apply, Equiv.symm_apply_apply] using hf.trans hg.symm

end
end Q484.Tensor



