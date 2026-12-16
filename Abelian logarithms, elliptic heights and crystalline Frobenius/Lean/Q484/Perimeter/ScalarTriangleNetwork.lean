import Q484.Perimeter.Triangle



import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Real
open Q484.Spectral (cartesianLength)
open scoped Classical
noncomputable section

private def triangleEdge : Fin 3 → Set (Fin 3) :=
  ![{0, 1}, {0, 2}, {1, 2}]

private def triangleSites : Set (Fin 3) := Set.univ

private theorem triangleEdge_nonempty (r : Fin 3) : (triangleEdge r).Nonempty := by
  fin_cases r <;> simp [triangleEdge]

private theorem triangle_edge_eq {n : ℕ} {I : Set (Fin 3)} {u v : Fin 3}
    (hu : u ∈ I) (hv : v ∈ I) (w : Fin 3 → Fin n)
    (h : fullDiagonal (𝕜 := 𝕜) I (Fin n) (fun s _ => w s) ≠ 0) : w u = w v := by
  unfold fullDiagonal at h
  by_cases h' : ∃ c, ∀ s (_ : s ∈ I), w s = c
  · obtain ⟨c, hc⟩ := h'
    exact (hc u hu).trans (hc v hv).symm
  · exact (h (ite_eq_right h')).elim

theorem triangle_matching_value (P : OrdinarySystem 𝕜 (Fin 3)) {n m : ℕ}
    (matching : TriangleMatching n m) :
    P.value (fun s => s ∈ triangleSites → Fin m)
      (fullDiagonal triangleSites (Fin m)) ≤
    ∏ r : Fin 3, P.value (fun s => s ∈ triangleEdge r → Fin n)
      (fullDiagonal (triangleEdge r) (Fin n)) := by
  obtain ⟨i, j, k, hm⟩ := matching
  let w : Fin 3 → Fin m → Fin n := ![j, i, k]
  let D := fun (s : Fin 3) => s ∈ triangleSites → Fin m
  let E := fun (r s : Fin 3) => s ∈ triangleEdge r → Fin n
  let T : ∀ r, (∀ s, E r s) → 𝕜 := fun r => fullDiagonal (triangleEdge r) (Fin n)
  let f : ∀ s, D s → ∀ r, E r s := fun s y r _ => w r (y (Set.mem_univ s))
  have he : (fun y : ∀ s, D s => siteProduct T (fun s => f s (y s))) =
      fullDiagonal triangleSites (Fin m) := by
    funext y
    let z (s : Fin 3) := y s (Set.mem_univ s)
    change (∏ r : Fin 3, fullDiagonal (𝕜 := 𝕜) (triangleEdge r) (Fin n)
      (fun s _ => w r (z s))) = fullDiagonal triangleSites (Fin m) y
    by_cases h : ∃ c : Fin m, ∀ s (hs : s ∈ triangleSites), y s hs = c
    · have hv : fullDiagonal (𝕜 := 𝕜) triangleSites (Fin m) y = 1 := ite_eq_left h
      rw [hv]
      obtain ⟨c, hc⟩ := h
      apply Finset.prod_eq_one
      intro r _
      exact ite_eq_left ⟨w r c, fun s _ => congrArg (w r) (hc s (Set.mem_univ s))⟩
    have hv : fullDiagonal (𝕜 := 𝕜) triangleSites (Fin m) y = 0 := ite_eq_right h
    rw [hv]
    by_contra hn
    have hne := Finset.prod_ne_zero_iff.mp hn
    have hpair (r u v : Fin 3) (hu : u ∈ triangleEdge r) (hv : v ∈ triangleEdge r) :
        w r (z u) = w r (z v) :=
      triangle_edge_eq hu hv (fun s => w r (z s)) (hne r (Finset.mem_univ _))
    obtain ⟨h₁, h₂⟩ := hm (z 0) (z 1) (z 2)
      (hpair 1 0 2 (by simp [triangleEdge]) (by simp [triangleEdge]))
      (hpair 0 0 1 (by simp [triangleEdge]) (by simp [triangleEdge]))
      (hpair 2 1 2 (by simp [triangleEdge]) (by simp [triangleEdge]))
    apply h
    refine ⟨z 1, fun s _ => ?_⟩
    change z s = z 1
    fin_cases s
    · exact h₁
    · rfl
    · exact h₂.symm
  have hv := P.pullback_le (D := D) (E := fun s => ∀ r, E r s) f (siteProduct T)
  rw [he, P.mult (Fin 3) E T] at hv
  exact hv

theorem triangle_compare {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    {a b x : ℝ × ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hp : 0 < Δ {a,b,x}) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (matchings : TriangleMatching n m) :
    Real.log m * Δ {a,b,x} ≤ Real.log n * (Δ {a,b} + Δ {a,x} + Δ {b,x}) := by
  let p : Fin 3 → ℝ × ℝ := ![a,b,x]
  have pinj : Function.Injective p := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [p, hab, hax, hbx, Ne.symm hab, Ne.symm hax, Ne.symm hbx]
  have hr : Set.range p = {a,b,x} := by
    ext y
    simp [p, eq_comm, or_comm, or_left_comm, or_assoc]
  have ap : 0 < Δ (Set.range p) := by rwa [hr]
  let P := G.atSites _ p pinj ap
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  have law (I : Set (Fin 3)) (hi : I.Nonempty) (d : ℕ) [NeZero d] :
      Δ (Set.range p) * log (P.value (fun s => s ∈ I → Fin d) (fullDiagonal I (Fin d))) =
        log d * Δ (p '' I) := by
    have hl := diag (Fin 3) p pinj ap I hi (Fin d)
    rw [Fintype.card_fin, ← mul_div_assoc, ← mul_div_assoc] at hl
    rw [mul_comm (log _)]
    exact (div_left_inj₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne').mp hl
  have hv := triangle_matching_value P matchings
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (fullDiagonal_positive P triangleSites (Fin m)) hv) ap.le
  have hpos (r : Fin 3) := fullDiagonal_positive P (triangleEdge r) (Fin n)
  rw [law triangleSites Set.univ_nonempty m, triangleSites, Set.image_univ, Real.log_prod
    (fun r _ => (hpos r).ne'), Finset.mul_sum] at hlog
  have hedge (r : Fin 3) := law (triangleEdge r) (triangleEdge_nonempty r) n
  simp only [hedge, Fin.sum_univ_three] at hlog
  rw [hr] at hlog
  simpa [triangleEdge, p, Set.image_insert_eq, mul_add] using hlog

end
end Q484.Perimeter.Scalar

