import Q484.JointCrystal.CurvePureGroup

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal
attribute [local instance] primeFact

theorem liftDetOne (p : ℕ) [Fact p.Prime] (A : Mat2 (ZMod p)) (ha : A.det = 1) :
    ∃ B : (Mat2 ℤ_[p])ˣ, B.val.det = 1 ∧ (glReduction p B).val = A := by
  obtain ⟨z,rfl⟩ := fiveShears_surj A ha
  let U := fun i : Fin 5 => !![(1 : ℤ_[p]), (z i).val; 0, 1]
  let L := fun i : Fin 5 => !![(1 : ℤ_[p]), 0; (z i).val, 1]
  let B := U 0 * L 1 * U 2 * L 3 * U 4
  have hd : B.det = 1 := by
    unfold B
    simp only [Matrix.det_mul]
    simp [U, L, Matrix.det_fin_two]
  have h : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one)
  refine ⟨h.unit, hd, ?_⟩
  change PadicInt.toZMod.mapMatrix B = _
  unfold B
  simp only [map_mul]
  have hu (i : Fin 5) : PadicInt.toZMod.mapMatrix (U i) = upperShear (z i) := by
    ext a b
    change PadicInt.toZMod (U i a b) = _
    fin_cases a <;> fin_cases b <;> simp [U,upperShear,ZMod.natCast_zmod_val]
  have hl (i : Fin 5) : PadicInt.toZMod.mapMatrix (L i) = lowerShear (z i) := by
    ext a b
    change PadicInt.toZMod (L i a b) = _
    fin_cases a <;> fin_cases b <;> simp [L,lowerShear,ZMod.natCast_zmod_val]
  simp only [hu,hl,fiveShears]

variable {G : Type} [Group G]

theorem jointOpenPure
    (r : G →* (∀ p : Nat.Primes, sameDet ℤ_[p.val])) (ho : IsOpen (Set.range r)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ A : Mat2 (ZMod p.val), A.det = 1 →
      ∃ g, (glReduction p.val (r g p).val.1).val = A ∧
        glReduction p.val (r g p).val.2 = 1 := by
  filter_upwards [open_image_surjective r ho] with p hp
  intro A ha
  obtain ⟨B,hd,hB⟩ := liftDetOne _ A ha
  let t : sameDet ℤ_[p.val] := ⟨(B,1), by
    change B.val.det = (1 : Mat2 ℤ_[p.val]).det
    rw [hd,Matrix.det_one]⟩
  obtain ⟨g,hg⟩ := hp t
  change r g p = t at hg

  exact ⟨g, by rw [hg]; exact hB, by rw [hg]; exact map_one _⟩

theorem cmOpenPure
    (r s : G →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (ho : IsOpen (Set.range r)) (comm : ∀ g h, s g * s h = s h * s g) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, (2 : ZMod p.val) ≠ 0 →
      ∀ A : Mat2 (ZMod p.val), A.det = 1 →
      ∃ g, (glReduction p.val (r g p)).val = A ∧ glReduction p.val (s g p) = 1 := by
  filter_upwards [glReduction_open_image r ho] with p hp
  intro ht
  let red : (∀ q : Nat.Primes, (Mat2 ℤ_[q.val])ˣ) →* (Mat2 (ZMod p.val))ˣ :=
    { toFun := fun x => glReduction p.val (x p)
      map_one' := map_one _
      map_mul' := fun x y => map_mul (glReduction p.val) (x p) (y p) }
  apply cmPure (red.comp r) (red.comp s) _ _ ht
  · intro g h
    exact (map_mul red _ _).symm.trans ((congrArg red (comm g h)).trans (map_mul red _ _))
  · intro M hM
    have h : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
    obtain ⟨g,hg⟩ := hp h.unit
    exact ⟨g,congrArg Units.val hg⟩

end Q484.JointCrystal

