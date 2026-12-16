import Q473Plus.Elliptic.Tail
import Q473Plus.Elliptic.Transfer
import Q473Plus.Elliptic.Representation

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime]

theorem det_relation (c : ℤ_[p]) (x : Triple ℤ_[p])
    (h : (rep (1+2*c) x).det = 1) : normForm x = c*(1+c) := by
  simp [Matrix.det_fin_two,rep,scalarPlus,matrix] at h
  unfold normForm
  apply mul_left_cancel₀ (show (4 : ℤ_[p]) ≠ 0 by norm_num)
  linear_combination -h

variable (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])) (N j : ℕ)

def back (z : Subgroup.derivedSeries H (N+j)) : Subgroup.derivedSeries H N :=
  ⟨z.val⁻¹, (Subgroup.derivedSeries H N).inv_mem
    (Subgroup.derivedSeries_antitone H (Nat.le_add_right N j) z.property)⟩

theorem back_range : Set.range (back H N j) =
    (Subgroup.derivedSeries (Subgroup.derivedSeries H N) j :
      Set (Subgroup.derivedSeries H N)) := by
  ext g
  constructor
  · rintro ⟨z,rfl⟩
    have h := (derivedTail (G := H) N j).ge
      ((Subgroup.derivedSeries H (N+j)).inv_mem z.property)
    obtain ⟨u,hu,he⟩ := h
    have e : u = back H N j z := Subtype.ext he
    exact e ▸ hu
  · intro hg
    have hm : g.val ∈ Subgroup.derivedSeries H (N+j) := by
      rw [← derivedTail N j]
      exact ⟨g,hg,rfl⟩
    exact ⟨⟨g.val⁻¹,(Subgroup.derivedSeries H (N+j)).inv_mem hm⟩,Subtype.ext (inv_inv _)⟩

def dual (g : Subgroup.derivedSeries H N) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  (g⁻¹).val.val.valᵀ

def dualHom : Subgroup.derivedSeries H N →* Matrix (Fin 2) (Fin 2) ℤ_[p] where
  toFun := dual H N
  map_one' := by simp [dual]
  map_mul' g h := by
    unfold dual
    rw [_root_.mul_inv_rev]
    exact Matrix.transpose_mul (h⁻¹).val.val.val (g⁻¹).val.val.val

theorem actual_image (C : Chart ℤ_[p] (Subgroup.derivedSeries H N))
    (c : Subgroup.derivedSeries H N → ℤ_[p])
    (u : Subgroup.derivedSeries H N → ℤ_[p]ˣ)
    (hu : ∀ g, (u g : ℤ_[p]) = 1+c g)
    (form : ∀ g, dual H N g = rep (1+2*c g) (C.t g))
    (det : ∀ g, (dual H N g).det = 1) :
    (integralCoinvariants H (N+j)).map integralInclusion =
      act (traceModule C (Subgroup.derivedSeries (Subgroup.derivedSeries H N) j)) := by
  have ch (g) : normForm (C.t g) = c g * (1+c g) :=
    det_relation _ _ (by rw [← form]; exact det g)
  let U := fun g => correction _ _ (ch g) (u g) (hu g)
  have factor (z : Subgroup.derivedSeries H (N+j)) (w : Fin 2 → ℤ_[p]) :
      evaluate w (tracePart (C.t (back H N j z))) =
        integralInclusion (integralTranspose H (N+j) z (U (back H N j z) w) -
          U (back H N j z) w) := by
    have h := integral_factor _ _ (ch (back H N j z)) (u _) (hu _) w
    have eq : dual H N (back H N j z) = z.val.val.valᵀ := by
      simp [dual,back]
    rw [form] at eq
    unfold rep at eq
    rw [eq] at h
    exact h
  rw [image_eq H (N+j) ((tracePart ∘ C.t) ∘ back H N j) (U ∘ back H N j) factor]
  rw [traceModule,moduleOf,Submodule.map_span,Set.range_comp,back_range,Set.image_comp]

end Q473Plus.Elliptic.Theta
