import Q484.Mixed.Galois
import Q484.Main.PrimeStability

open CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Geometry Q484.Main Q484.Readout Q484.Mixed

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]

theorem mixed_cd_eventual_window (E : VectorExtension A) (T : Type) [Fintype T]
    (R : E.points × Additive (T → Kˣ))
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R.1).toMul))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K)^z i) = 1 → z = 0)
    {c : ℕ} (cd : SchemeRemond E T R c Ω) (hc : 0 < c)
    (Idx : Type) [Fintype Idx] [DecidableEq Idx]
    (k : ℕ) (N y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hd : ∀ᶠ r in atTop, 0 < N r ∧ ∀ p : ↥(primeWindowSet (y r)), p.val ∣ N r)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    (Q : ∀ r, vectorPoints E T (L r))
    (label : ∀ r, (Idx → ZMod (N r)) →+ vectorPoints E T (L r))
    (data : ∀ᶠ r in atTop,
      N r • Q r = vectorMarked E T R ∧
      Function.Injective (label r) ∧
      ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ v, label r v = t) :
    ∃ ρ : ∀ r, ∀ p : ↥(primeWindowSet (y r)), (L r ≃ₐ[K] L r) →*
        (((Fin k → Letter Idx) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin k → Letter Idx) → ZMod p.val)),
      (∀ᶠ r in atTop, ∀ p : ↥(primeWindowSet (y r)), ∀ h : p.val ∣ N r, ∀ [NeZero (N r)],
        ∀ (hi : Function.Injective (label r))
          (ho : ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ v, label r v = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, vectorAct E T g (N r • Q r) = N r • Q r),
        letI := vectorAction E T (L r)
        ρ r p = galOrdered h (label r) hi ho (Q r) hf k) ∧
      ∀ b : Idx → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(primeWindowSet (y r)),
        ∃ g : L r ≃ₐ[K] L r, ∀ z : (Fin k → Letter Idx) → ZMod p.val,
          ρ r p g z = ((intTensorShear k b).map (Int.castRingHom (ZMod p.val))).mulVec z := by

  let valid := fun r =>
    N r • Q r = vectorMarked E T R ∧
    Function.Injective (label r) ∧
    ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ v, label r v = t
  let ρ := fun r (p : ↥(primeWindowSet (y r))) =>
    if h : N r ≠ 0 ∧ p.val ∣ N r ∧ valid r then
      letI : NeZero (N r) := ⟨h.1⟩
      letI := vectorAction E T (L r)
      let hf : ∀ g : L r ≃ₐ[K] L r, vectorAct E T g (N r • Q r) = N r • Q r :=
        fun g => by rw [h.2.2.1, vectorAct_marked]
      galOrdered h.2.1 (label r) h.2.2.2.1 h.2.2.2.2 (Q r) hf k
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
  letI := vectorAction E T (L r)
  have hlt : c < p.val := hlarge.trans_lt (primeWindow_mem p.property).1
  have cop : c.Coprime p.val := ((primeWindow_mem p.property).2.2.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hc h))).symm
  have hQ : N r • vectorTower E T (L r) Ω (Q r) = vectorMarked E T R := by
    rw [← map_nsmul, hv.1, vectorTower_marked]
  have full := remond_full E T R (extend_support _ hdense) hind
    (remond_of_scheme E T cd) _ hQ
  obtain ⟨τ, v, action⟩ := vector_orbit E T (hr.2 p) cop R _ hQ
    ((vectorTower E T (L r) Ω).comp (label r)) full (fun i => (b i : ZMod p.val))
  have hf (g : L r ≃ₐ[K] L r) : vectorAct E T g (N r • Q r) = N r • Q r := by
    rw [hv.1, vectorAct_marked]
  have inj := vectorTower_injective E T (L r) Ω
  suffices orbit : ∃ g : L r ≃ₐ[K] L r, ∃ w : Idx → ZMod (N r),
      ∀ (x : ℕ) (u : Idx → ZMod (N r)) (S : Idx → Idx → ZMod (N r)),
        vectorAct E T g (x • Q r + label r u) = x • Q r + label r (u + x • w) ∧
        (∀ i, vectorAct E T g (label r (S i)) = label r (S i)) ∧
        residueRow (hr.2 p) x (u + x • w) S =
          coordinateShear (fun i => (b i : ZMod p.val)) (residueRow (hr.2 p) x u S) by
    obtain ⟨g, hg⟩ := ordered_grid E T (hr.2 p) (label r) hv.2.1 hv.2.2 (Q r) hf b orbit
    exact ⟨g, hg k⟩
  refine ⟨τ.restrictNormal (L r), v, ?_⟩
  intro x u S
  obtain ⟨row, columns, shear⟩ := action x u S
  refine ⟨inj ?_, ?_, shear⟩
  · rw [vectorTower_act]
    simp only [map_add (vectorTower E T (L r) Ω), map_nsmul (vectorTower E T (L r) Ω)]
    exact row
  · intro i
    apply inj
    rw [vectorTower_act]
    exact columns i

end Q484.Quant
