import Q484.CrystalFull.ManyComm
import Q484.JointCrystal.CurvePureOpen
import Q484.JointCrystal.CurveTateContinuous

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ]

def equalDet (σ R : Type) [CommRing R] [IsDomain R] :
    Subgroup (σ → (Frame R)ˣ) where
  carrier := {u | ∀ i j, (u i).val.det = (u j).val.det}
  one_mem' := by intros i j; rfl
  mul_mem' := by
    intro a b ha hb i j
    change ∀ i j, (a i).val.det = (a j).val.det at ha
    change ∀ i j, (b i).val.det = (b j).val.det at hb
    simp only [Pi.mul_apply,Units.val_mul,Matrix.det_mul,ha i j,hb i j]
  inv_mem' := by
    intro a ha i j
    change ∀ i j, (a i).val.det = (a j).val.det at ha
    change ((a i)⁻¹).val.det = ((a j)⁻¹).val.det
    have h : (a i).val.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (a i).isUnit).ne_zero
    apply mul_left_cancel₀ h
    rw [← Matrix.det_mul,Units.mul_inv,Matrix.det_one,ha i j,
      ← Matrix.det_mul,Units.mul_inv,Matrix.det_one]

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

def reducedPair (p : Nat.Primes) (i : Option σ) :
    (L ≃ₐ[K] L) →* (Frame (ZMod p.val))ˣ where
  toFun g := glReduction p.val ((d i).tate g p)
  map_one' := by rw [map_one]; exact map_one _
  map_mul' g h := by rw [map_mul]; exact map_mul _ _ _

def familyTate (hd : ∀ g p i j,
    ((d (some i)).tate g p).val.det = ((d (some j)).tate g p).val.det) :
    (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, equalDet σ ℤ_[p.val]) where
  toFun g p := ⟨fun i => (d (some i)).tate g p,hd g p⟩
  map_one' := by
    funext p
    apply Subtype.ext
    funext i
    exact congrFun (map_one (d (some i)).tate) p
  map_mul' g h := by
    funext p
    apply Subtype.ext
    funext i
    exact congrFun (map_mul (d (some i)).tate g h) p

theorem familyTate_isolated
    (hd : ∀ g p i j, ((d (some i)).tate g p).val.det = ((d (some j)).tate g p).val.det)
    (ho : IsOpen (Set.range (familyTate d hd)))
    (cm : ∀ g h, (d none).tate g * (d none).tate h = (d none).tate h * (d none).tate g) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, (2 : ZMod p.val) ≠ 0 → (3 : ZMod p.val) ≠ 0 →
      ∀ (s : σ) (z : Fin 5 → ZMod p.val),
        Isolated (reducedPair d p) s (fiveShears z) := by
  filter_upwards [open_image_surjective (familyTate d hd) ho] with p hp
  intro h₂ h₃ s z
  refine isolated_word _ ?_ s ?_ h₂ h₃ z
  · intro g h
    change glReduction p.val _ * glReduction p.val _ = glReduction p.val _ * glReduction p.val _
    rw [← map_mul,← map_mul]
    exact congrArg (glReduction p.val) (congrFun (cm g h) p)
  · intro A ha
    obtain ⟨B,hB,hred⟩ := liftDetOne p.val A ha
    let T := fun i : σ => if i = s then B else (1 : (Frame ℤ_[p.val])ˣ)
    have ht (i : σ) : (T i).val.det = 1 := by
      unfold T
      split
      · exact hB
      · exact Matrix.det_one
    let u : equalDet σ ℤ_[p.val] := ⟨T, fun i j => (ht i).trans (ht j).symm⟩
    obtain ⟨g,hg⟩ := hp u
    change familyTate d hd g p = u at hg
    have he (i : σ) : (d (some i)).tate g p = T i := congrFun (congrArg Subtype.val hg) i
    refine ⟨g,?_,fun i hi => ?_⟩
    · change (glReduction p.val ((d (some s)).tate g p)).val = A
      rw [he]
      simpa [T] using hred
    · change glReduction p.val ((d (some i)).tate g p) = 1
      rw [he]
      simp [T,hi]

end
end Q484.CrystalFull

