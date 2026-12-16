import Q484.Spectral.LatticeLocalValue

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g)
    (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (i : latticeFillings (chamberPorts P c))

include split

theorem latticeSample_split (j : Fin m) :
    latticeCellY (chamberPorts P c) i.2.1 i.2.2 ((e j).2, (e j).1) =
      ((latticeSample (K := ℝ) c e E i j + (latticeSample (K := ℝ) c e Z i j +
        latticeSample (K := ℝ) c e G i j) : ℝ) : ℂ) := by
  rw [← latticeCellMatrix_entry]
  exact split _ _

theorem latticeSample_prod (s : Finset (Fin m)) :
    (∏ j, if j ∈ s then (latticeSample (K := ℝ) c e E i j : ℂ) else
      latticeSample c e (latticeCellMatrix c) i j - (latticeSample (K := ℝ) c e E i j : ℂ)) =
    (∏ j ∈ s, (latticeSample (K := ℝ) c e E i j : ℂ)) *
      ∏ j ∈ sᶜ, ((latticeSample (K := ℝ) c e Z i j : ℂ) + (latticeSample (K := ℝ) c e G i j : ℂ)) := by
  have hu : s ∪ sᶜ = Finset.univ := by ext j; simp
  have hd : Disjoint s sᶜ := disjoint_compl_right
  conv_lhs => rw [← hu, Finset.prod_union hd]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun j hj => ite_eq_left hj
  · refine Finset.prod_congr rfl fun j hj => ?_
    have he : latticeSample c e (latticeCellMatrix c) i j =
        ((latticeSample (K := ℝ) c e E i j + (latticeSample (K := ℝ) c e Z i j +
          latticeSample (K := ℝ) c e G i j) : ℝ) : ℂ) := latticeSample_split c e E Z G split i j
    rw [ite_eq_right (Finset.mem_compl.mp hj), he, Complex.ofReal_add,
      Complex.ofReal_add, add_sub_cancel_left]

theorem latticeSample_prod_real (s : Finset (Fin m)) :
    (∏ j, if j ∈ s then (latticeSample (K := ℝ) c e E i j : ℂ) else
      latticeSample c e (latticeCellMatrix c) i j - (latticeSample (K := ℝ) c e E i j : ℂ)) =
    (((∏ j ∈ s, latticeSample (K := ℝ) c e E i j) *
      ∏ j ∈ sᶜ, (latticeSample (K := ℝ) c e Z i j + latticeSample (K := ℝ) c e G i j) : ℝ) : ℂ) := by
  rw [latticeSample_prod c e E Z G split i s]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add]

end
end Q484.Spectral
