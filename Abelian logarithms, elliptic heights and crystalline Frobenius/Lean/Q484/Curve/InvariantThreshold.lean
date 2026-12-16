import Q484.Curve.GenericSimpleOrder
import Q484.Curve.InvariantRows
namespace Q484.Curve
open Module

theorem simple_invariant_threshold {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (a : ι → ℕ) (B : ι → Type*) (b₀ : ∀ j, B j)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n)
    (e : ∀ j, (Fin (min (m*n) (a j)) ⊕ Fin (a j - min (m*n) (a j))) ≃ Fin (a j))
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - min (m*n) (a j)) := by
  classical
  have hlt : m * n < d * n := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (Fintype.card ι * n) h
    omega
  let s := fun j => finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1)))
  have hs : ∀ j, 1 ≤ s j := by
    intro j
    let p : Fin (a j) := ⟨0, by rw [ha]; omega⟩
    let w : curveStack (e j) (fun b p => A j b (Pi.single p 1)) :=
      ⟨fun q => A j (b₀ j) (Pi.single (e j q) 1), Submodule.subset_span ⟨b₀ j, rfl⟩⟩
    have hw : w ≠ 0 := by
      intro hw
      have hz : A j (b₀ j) (Pi.single p 1) = A j (b₀ j) 0 := by
        rw [map_zero]
        have he := congrArg (fun z : curveStack (e j) (fun b p => A j b (Pi.single p 1)) =>
          z.val ((e j).symm p)) hw
        simpa [w] using he
      simpa using congrFun (hinj j (b₀ j) hz) p
    letI := nontrivial_of_ne w 0 hw
    exact Module.finrank_pos
  change 2 ≤ ∑ j, s j * (a j - min (m * n) (a j))
  simp only [ha, min_eq_left hlt.le]
  exact hits_simple_threshold n d m g rank s hg hrank hgap hs

end Q484.Curve



