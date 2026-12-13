import LemmaOne

namespace E949
variable {ι : Type} {q x w z t u a₀ : ι → ℚ} {ξ : ι}
    {U D : Set (ι → ℚ)} {a : ℚ}

def replaceMap (ξ : ι) (x w : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun v := v - (v ξ / x ξ) • (x-w)
  map_add' := by
    intro v r
    simp only [Pi.add_apply,add_div,add_smul]
    abel
  map_smul' := by
    intro c v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,smul_sub,smul_smul,
      mul_div_assoc]

theorem replace_fixed (x w : ι → ℚ) (h : q ξ = 0) : replaceMap ξ x w q = q := by
  change q - (q ξ / x ξ) • (x-w) = q
  simp [h]

theorem replace_mid (ξ : ι) (x w z t : ι → ℚ) :
    replaceMap ξ x w (mid z t) = mid (replaceMap ξ x w z) (replaceMap ξ x w t) := by
  funext i
  simp only [replaceMap,LinearMap.coe_mk,AddHom.coe_mk,mid,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem Mix.replace_map (x w : ι → ℚ) (hq : q ξ = 0) (h : Mix q U z a) :
    Mix q (replaceMap ξ x w '' U) (replaceMap ξ x w z) a := by
  induction h with
  | point => rw [replace_fixed x w hq]; exact Mix.point
  | offset hu => exact Mix.offset ⟨_,hu,rfl⟩
  | pair _ _ ih ik => rw [replace_mid]; exact Mix.pair ih ik

theorem replace_sub (x w : ι → ℚ) (h : (z-t) ξ = 0) :
    replaceMap ξ x w z - replaceMap ξ x w t = z-t := by
  rw [← map_sub,replace_fixed x w h]

theorem replace_offset (hx : x ξ ≠ 0) (ha : a₀ ξ = 0) (hw : w ∈ D)
    (hD : ∀ v ∈ D, v ξ = 0) (closed : ∀ v ∈ D, ∀ r ∈ D, mid v r ∈ D)
    (hu : a₀ + u ∈ dyHull (insert x D)) :
    a₀ + replaceMap ξ x w u ∈ D := by
  have h : ∀ {v c}, Mix x D v c → replaceMap ξ x w v ∈ D := by
    intro v c hv
    induction hv with
    | point =>
      change x - (x ξ / x ξ) • (x-w) ∈ D
      rwa [div_self hx,one_smul,sub_sub_cancel]
    | offset hv => rwa [replace_fixed x w (hD _ hv)]
    | pair _ _ ih ik => rw [replace_mid]; exact closed _ ih _ ik
  obtain ⟨_,hm⟩ := dyHull_mix.mp hu
  have he := h hm
  rwa [map_add,replace_fixed x w ha] at he

#print axioms Mix.replace_map
#print axioms replace_sub
#print axioms replace_offset
end E949
