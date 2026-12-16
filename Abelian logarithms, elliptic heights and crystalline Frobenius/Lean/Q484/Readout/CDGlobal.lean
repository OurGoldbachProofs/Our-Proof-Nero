import Q484.Readout.GlobalOrdered
import Q484.Readout.CDLevels
import Q484.Main.PrimeStability

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}

include ac nf in
theorem cd_global_window (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (Idx : Type) [Fintype Idx] [DecidableEq Idx]
    (k : ℕ) (N y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hd : ∀ᶠ r in atTop, 0 < N r ∧ ∀ p : ↥(primeWindowSet (y r)), p.val ∣ N r)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    (Q : ∀ r, fieldRows E.total (L r))
    (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
    (data : ∀ᶠ r in atTop,
      N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
      Function.Injective (label r) ∧
      ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t) :
    ∃ ρ : ∀ r, (L r ≃ₐ[K] L r) →* CoordinateAut (Fin k → Letter Idx) (N r),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)],
        ∀ (hi : Function.Injective (label r))
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r),
        ρ r = globalOrdered (label r) hi ho (Q r) hf k) ∧
      ∀ᶠ r in atTop, ∀ p : ↥(primeWindowSet (y r)), ∀ h : p.val ∣ N r,
        ∀ b : Idx → ℤ, ∃ g : L r ≃ₐ[K] L r, ∀ z : (Fin k → Letter Idx) → ZMod p.val,
          reduceRepresentation h (ρ r) g z =
            ((intTensorShear k b).map (Int.castRingHom (ZMod p.val))).mulVec z := by
  obtain ⟨c, _, full⟩ := cd_all_levels E R hdense cd
  let valid := fun r =>
    N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
    Function.Injective (label r) ∧
    ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t
  let ρ := fun r =>
    if h : N r ≠ 0 ∧ valid r then
      letI : NeZero (N r) := ⟨h.1⟩
      globalOrdered (label r) h.2.2.1 h.2.2.2 (Q r)
        (divisionFixed E (N r) R (Q r) h.2.1) k
    else 1
  refine ⟨ρ, ?_, ?_⟩
  · filter_upwards [data] with r hr
    intro _ hi ho hf
    dsimp only [ρ]
    rw [dif_pos ⟨NeZero.ne (N r), hr⟩]
  filter_upwards [hd, data, hy.eventually (eventually_ge_atTop c)] with r hr hv hlarge
  intro p h b
  letI : NeZero (N r) := ⟨hr.1.ne'⟩
  dsimp only [ρ]
  rw [dif_pos ⟨hr.1.ne', hv⟩, globalOrdered_reduce]
  obtain ⟨τ, hτ⟩ := full (L r) Idx (N r) (Q r) hv.1 (label r) hv.2.1 hv.2.2
    p.val (Nat.succ_le_of_lt (hlarge.trans_lt (primeWindow_mem p.property).1)) h b
  exact ⟨τ, hτ k⟩

end Q484.Readout
