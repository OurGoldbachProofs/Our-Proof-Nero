import Q484.Readout.CDLevels
import Q484.Main.PrimeStability

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Main

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}

include ac nf in
theorem cd_eventual_window (E : VectorExtension A) (R : E.points)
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
    ∃ ρ : ∀ r, ∀ p : ↥(primeWindowSet (y r)), (L r ≃ₐ[K] L r) →*
        (((Fin k → Letter Idx) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin k → Letter Idx) → ZMod p.val)),
      (∀ᶠ r in atTop, ∀ p : ↥(primeWindowSet (y r)), ∀ h : p.val ∣ N r, ∀ [NeZero (N r)],
        ∀ (hi : Function.Injective (label r))
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r),
        ρ r p = galOrdered h (label r) hi ho (Q r) hf k) ∧
      ∀ b : Idx → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(primeWindowSet (y r)),
        ∃ g : L r ≃ₐ[K] L r, ∀ z : (Fin k → Letter Idx) → ZMod p.val,
          ρ r p g z = ((intTensorShear k b).map (Int.castRingHom (ZMod p.val))).mulVec z := by
  obtain ⟨c, _, full⟩ := cd_all_levels E R hdense cd
  let valid := fun r =>
    N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
    Function.Injective (label r) ∧
    ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t
  let ρ := fun r (p : ↥(primeWindowSet (y r))) =>
    if h : N r ≠ 0 ∧ p.val ∣ N r ∧ valid r then
      letI : NeZero (N r) := ⟨h.1⟩
      galOrdered h.2.1 (label r) h.2.2.2.1 h.2.2.2.2 (Q r)
        (divisionFixed E (N r) R (Q r) h.2.2.1) k
    else 1
  refine ⟨ρ, ?_, ?_⟩
  · filter_upwards [data] with r hr
    intro p h _ hi ho hf
    dsimp only [ρ]
    rw [dif_pos ⟨NeZero.ne (N r), h, hr⟩]
  intro b
  filter_upwards [hd, data, hy.eventually (eventually_ge_atTop c)] with r hr hv hlarge
  intro p
  letI : NeZero (N r) := ⟨hr.1.ne'⟩
  dsimp only [ρ]
  rw [dif_pos ⟨hr.1.ne', hr.2 p, hv⟩]
  obtain ⟨τ, hτ⟩ := full (L r) Idx (N r) (Q r) hv.1 (label r) hv.2.1 hv.2.2
    p.val (Nat.succ_le_of_lt (hlarge.trans_lt (primeWindow_mem p.property).1)) (hr.2 p) b
  exact ⟨τ, hτ k⟩

end Q484.Readout
