import Mathlib

namespace Q484.Height

/- Lines 2166–2258. Algebra of the action after the Kummer and duality
   inputs. The pure columns and x are fixed during these translations. -/
variable {K I : Type*} [Field K]

def markDet (v u : K × K) : K := v.1 * u.2 - v.2 * u.1

def markShift (n x : K) (v u : K × K) : K × K :=
  (v.1 + n*x*u.1, v.2 + n*x*u.2)

def markCentral (e x z c : K) (v u : K × K) : K :=
  z + e * markDet v u + x*c

theorem markShift_swap (n x : K) (v u w : K × K) :
    markShift n x (markShift n x v w) u =
    markShift n x (markShift n x v u) w := by
  ext <;> simp only [markShift] <;> ring

theorem markCentral_commutator (e n x z c d : K) (v ui uj wi wj : K × K) :
    markCentral e x (markCentral e x z d v wj) c (markShift n x v wi) uj -
    markCentral e x (markCentral e x z c v uj) d (markShift n x v ui) wj =
    e*n*x*(markDet wi uj - markDet ui wj) := by
  unfold markCentral markDet markShift
  ring

def markBracket (e n : K) (u w : I → K × K) (p : I × I) : K :=
  e*n*(markDet (w p.1) (u p.2) - markDet (u p.1) (w p.2))

theorem markBracket_single [LinearOrder I] (e n : K) (he : e ≠ 0) (hn : n ≠ 0)
    (ht : (2 : K) ≠ 0) (i j : I) (hij : i ≤ j) (a : K) :
    ∃ u w : I → K × K, ∀ k l : I, k ≤ l →
      markBracket e n u w (k,l) = if k = i ∧ l = j then a else 0 := by
  refine ⟨fun t => (0, if t = j then 1 else 0),
    fun t => (if t = i then a / (e*n*(if i = j then 2 else 1)) else 0, 0), ?_⟩
  intro k l hkl
  simp only [markBracket, markDet]
  by_cases h : i = j
  · subst j
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp [hk, hl] <;> field_simp <;> ring
  · have no : ¬ (k = j ∧ l = i) := by
      rintro ⟨rfl, rfl⟩
      exact h (le_antisymm hij hkl)
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j <;> simp [hl, h] <;> field_simp <;> ring
    · by_cases hkj : k = j
      · have hli : l ≠ i := fun t => no ⟨hkj,t⟩
        simp [hk, hli]
      · simp [hk, hkj]

theorem markCenter_full [LinearOrder I] [Fintype I] (e n : K)
    (he : e ≠ 0) (hn : n ≠ 0) (ht : (2 : K) ≠ 0)
    (H : AddSubgroup ({p : I × I // p.1 ≤ p.2} → K))
    (hb : ∀ u w : I → K × K, (fun p => markBracket e n u w p.val) ∈ H) :
    H = ⊤ := by
  classical
  apply top_unique
  intro z _
  have each : ∀ p : {p : I × I // p.1 ≤ p.2},
      (fun q => if q = p then z p else 0) ∈ H := by
    intro p
    obtain ⟨u,w,hw⟩ := markBracket_single e n he hn ht p.val.1 p.val.2 p.property (z p)
    have eq : (fun q : {p : I × I // p.1 ≤ p.2} => if q = p then z p else 0) =
        (fun q => markBracket e n u w q.val) := by
      funext q
      change (if q = p then z p else 0) = markBracket e n u w (q.val.1,q.val.2)
      rw [hw _ _ q.property]
      simp only [Subtype.ext_iff, Prod.ext_iff]
    rw [eq]
    exact hb u w
  have eq : (∑ p : {p : I × I // p.1 ≤ p.2},
      (fun q => if q = p then z p else (0 : K))) = z := by
    funext q
    simp [Finset.sum_apply]
  exact eq ▸ (show (∑ p : {p : I × I // p.1 ≤ p.2},
      (fun q => if q = p then z p else (0 : K))) ∈ H from
      H.sum_mem (fun p _ => each p))

theorem markOrbit {J : Type*} (fst snd : J → I) (e n x : K)
    (hn : n ≠ 0) (hx : x ≠ 0) (v y : I → K × K) (z t : J → K) :
    ∃ (u : I → K × K) (c : J → K),
      (∀ i, markShift n x (v i) (u i) = y i) ∧
      ∀ p, markCentral e x (z p) (c p) (v (fst p)) (u (snd p)) = t p := by
  let u : I → K × K := fun i =>
    (((y i).1 - (v i).1)/(n*x), ((y i).2 - (v i).2)/(n*x))
  refine ⟨u, fun p => (t p - z p - e*markDet (v (fst p)) (u (snd p)))/x, ?_, ?_⟩
  · intro i
    ext <;> simp only [markShift, u] <;> field_simp <;> ring
  · intro p
    unfold markCentral
    field_simp <;> ring

def markColumn (a b c d n : K) (v : K × K) : K × K :=
  (-n*(a*v.1 + b*v.2), -n*(c*v.1 + d*v.2))

def markRecover (a b c d n : K) (v : K × K) : K × K :=
  ((b*v.2-d*v.1)/(n*(a*d-b*c)), (c*v.1-a*v.2)/(n*(a*d-b*c)))

theorem markRecover_column (a b c d n : K) (hn : n ≠ 0)
    (hs : a*d-b*c ≠ 0) (v : K × K) :
    markRecover a b c d n (markColumn a b c d n v) = v := by
  ext <;> simp only [markRecover, markColumn] <;>
    apply (div_eq_iff (mul_ne_zero hn hs)).mpr <;> ring

theorem marked_form_sample {J : Type*} (a b c d n τ : K)
    (hn : n ≠ 0) (hs : a*d-b*c = τ) (ht : τ ≠ 0)
    (h : ℕ) (f : (I → K × K) → (J → K) → K)
    (l : I → K × K) (g : J → K) :
    (a*d-b*c)^h * f
      (fun i => markRecover a b c d n (markColumn a b c d n (l i)))
      (fun j => -τ*(-n*g j)/(n*(a*d-b*c))) = τ^h * f l g := by
  have hg : (fun j => -τ*(-n*g j)/(n*(a*d-b*c))) = g := by
    funext j
    rw [hs, div_eq_iff (mul_ne_zero hn ht)]
    ring
  rw [hg]
  have hdet : a*d-b*c ≠ 0 := by rw [hs]; exact ht
  simp only [markRecover_column a b c d n hn hdet, hs]

end Q484.Height
