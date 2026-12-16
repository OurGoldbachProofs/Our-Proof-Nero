import Q484.Upper.Galois
import Q484.Readout.MarkedGrid

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {V C : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

include ac nf in
theorem marked_stability (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hd : d = Fintype.card (Fin k → Letter Idx))
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)]
    (emb : fieldRows E.total Ω →+ C) (hinj : Function.Injective emb)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n)
    (u : V) (hu : exp u = emb (restrictPoints E.total (fieldPointArrow K Ω) R)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop,
      (∀ y : fieldRows E.total Ω, N r • y = 0 → ∃ x, towerPoints K (L r) Ω E.total x = y) ∧
      (∀ c : C, N r • c = 0 → ∃ x, emb x = c) ∧
      ∃ x : fieldRows E.total (L r), N r • towerPoints K (L r) Ω E.total x =
        restrictPoints E.total (fieldPointArrow K Ω) R) →
    (∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r) →
      ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (Q : fieldRows E.total (L r)) (label : (Idx → ZMod (N r)) →+ fieldRows E.total (L r)),
        emb (towerPoints K (L r) Ω E.total Q) = exp ((N r : ℂ)⁻¹ • u) →
        (∀ y, emb (towerPoints K (L r) Ω E.total (label y)) =
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) →
        ∀ (hi : Function.Injective label)
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ x, label x = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q) = N r • Q)
          (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
          (hB : ∀ l : ↥(P r), IsCompl (W r l) (B l))
          (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] W r l),
          letI : NumberField (L r) := towerNumberField K (L r)
          letI : IsGalois K (L r) := towerGalois K (L r)
          Nonempty (OrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
            (F r) B hB (globalOrdered label hi ho Q hf k)
            (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)))) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : Idx → ℂ,
        tensorShear k x z ∈ equationSpace ℂ (F r) := by
  intro F P N W fields models
  obtain ⟨_,hdiv⟩ := selected_moduli hb h
  obtain ⟨Q,label,hQ,hl,data⟩ := marked_grid_choices E R N L emb hinj e exp onto ker u hu
    ((hdiv.and fields).mono fun _ hh => ⟨hh.1.1,hh.2.1,hh.2.2.1⟩)
    (fields.mono fun _ hh => hh.2.2)
  choose B hB using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : NeZero l.val := ⟨(primeWindow_mem l.property).2.2.ne_zero⟩
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  apply galois_stability E R hdense cd hd h hb ha (Module.finrank ℚ K : ℝ)
    L Q label B hB data
  apply galois_upper E h a hb L Q label B hB
  filter_upwards [h,models,hQ,hl] with r hs hm hQr hlr
  intro _ haux hdv hi ho hf z
  exact hm hs haux hdv (Q r) (label r) hQr hlr hi ho hf (B r) (hB r) z

end Q484.Main

