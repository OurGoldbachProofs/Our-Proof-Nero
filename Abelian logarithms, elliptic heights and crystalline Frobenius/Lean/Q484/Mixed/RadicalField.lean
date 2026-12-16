import Q484.Mixed.RadicalDegree
import Q484.Mixed.RadicalNormal
import Q484.Mixed.RadicalUnramified
import Q484.Mixed.Divisible

open NumberField Q484.Division

namespace Q484.Mixed

theorem radical_field {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Fintype T]
    (D : IntermediateField K Ω) [NumberField D] [Normal K D] [FiniteDimensional K D]
    (S B : Finset ℕ) (N : ℕ) (hn : 0 < N)
    (hu : unramifiedOutside K D (S ∪ N.primeFactors))
    (hμ : ∀ z : Ω, z ^ N = 1 → z ∈ D)
    (a : T → Kˣ) (b c : T → 𝓞 K) (ha : ∀ i, (a i : K) = (b i : K) / (c i : K))
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v) :
    ∃ F : IntermediateField K Ω, ∃ _nf : NumberField F,
      FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      Module.finrank K F ≤ Module.finrank K D * N ^ Fintype.card T ∧
      unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) ∧
      ∃ z : T → Fˣ, ∀ i, z i ^ N = Units.map (algebraMap K F).toMonoidHom (a i) := by
  choose y hy using fun i => unit_pow_onto N hn (Units.map (algebraMap K Ω).toMonoidHom (a i))
  have eq (i : T) : (y i : Ω) ^ N = algebraMap K Ω (a i : K) :=
    (map_pow (Units.coeHom Ω) (y i) N).symm.trans (congrArg Units.val (hy i))
  let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
  obtain ⟨hf, hd⟩ := radical_degree D hn a y eq
  have : FiniteDimensional K F := hf
  have : Normal K F := radical_normal D hμ a y eq
  have : NumberField F := by
    have : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor <;> infer_instance
  have : IsGalois K D := by constructor <;> infer_instance
  have : IsGalois K F := by constructor <;> infer_instance
  refine ⟨F, inferInstance, hf, inferInstance, le_sup_left, hd,
    radical_unramified D F S B N hn hu b c y (fun i => by rw [eq, ha]) hB rfl, ?_⟩
  have mem (i : T) : (y i : Ω) ∈ F :=
    (show IntermediateField.adjoin K (Set.range (fun j => (y j : Ω))) ≤ F
      from le_sup_right) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  let r (i : T) : F := ⟨y i, mem i⟩
  have nz (i : T) : r i ≠ 0 := fun h => (y i).ne_zero (congrArg (fun z : F => (z : Ω)) h)
  refine ⟨fun i => Units.mk0 (r i) (nz i), fun i => Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  apply Subtype.ext
  exact (map_pow F.val (r i) N).trans (eq i)

end Q484.Mixed
