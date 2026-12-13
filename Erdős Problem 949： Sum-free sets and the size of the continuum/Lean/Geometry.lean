import Mathlib
namespace E949

variable {ι : Type} {U S : Set (ι → ℚ)} {p : ι → ℚ}

def mid (x y : ι → ℚ) : ι → ℚ := fun i => (x i + y i) / 2

/-- Dyadic combinations with the mass of the distinguished point recorded. -/
inductive Mix (p : ι → ℚ) (U : Set (ι → ℚ)) : (ι → ℚ) → ℚ → Prop
| point : Mix p U p 1
| offset {x} : x ∈ U → Mix p U x 0
| pair {x y a b} : Mix p U x a → Mix p U y b → Mix p U (mid x y) ((a+b)/2)

variable {x y : ι → ℚ} {a b : ℚ}

theorem Mix.bounds (h : Mix p U x a) : 0 ≤ a ∧ a ≤ 1 := by
  induction h with
  | point => norm_num
  | offset => norm_num
  | pair _ _ ih ik => constructor <;> linarith [ih.1, ih.2, ik.1, ik.2]

theorem Mix.full (h : Mix p U x a) (ha : a = 1) : x = p := by
  induction h with
  | point => rfl
  | offset => norm_num at ha
  | pair hx hy ih ik =>
    rw [ih (by linarith [hx.bounds.2,hy.bounds.2]), ik (by linarith [hx.bounds.2,hy.bounds.2])]
    funext i
    simp only [mid]
    ring

theorem Mix.outside (h : Mix p U x a) (i : ι) (hz : ∀ u ∈ U, u i = 0) :
    x i = a * p i := by
  induction h with
  | point => simp
  | offset hu => simp [hz _ hu]
  | pair _ _ ih ik => simp only [mid, ih, ik]; ring

/-- Replace every distinguished leaf by a fixed offset and translate by p. -/
theorem Mix.replace (h : Mix p U x a) {u : ι → ℚ} (hu : u ∈ U)
    (hp : ∀ v ∈ U, p + v ∈ S)
    (closed : ∀ v ∈ S, ∀ w ∈ S, mid v w ∈ S) :
    (fun i => p i + x i + a * (u i - p i)) ∈ S := by
  induction h with
  | point =>
    convert hp u hu using 1
    funext i
    simp only [Pi.add_apply]
    ring
  | offset hv => simpa [Pi.add_def] using hp _ hv
  | pair _ _ ih ik =>
    convert closed _ ih _ ik using 1
    funext i
    simp only [mid]
    ring

/-- T is the midpoint-closed slice of S agreeing with p off the low coordinates. -/
theorem strict_mass {T : Set (ι → ℚ)}
    (hx : Mix p U x a) (hy : Mix p U y b) (hab : b ≤ a)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ T)
    (closed : ∀ v ∈ T, ∀ w ∈ T, mid v w ∈ T)
    (sub : T ⊆ S) (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (neg : p ∉ S) (hd : x - y ∈ S)
    (slice : a - b = 1 → x - y ∈ T) :
    0 < a - b ∧ a - b < 1 := by
  obtain ⟨u, hu⟩ := hu
  have tx := hx.replace hu hp closed
  have ty := hy.replace hu hp closed
  constructor
  · by_contra! h
    apply free _ hd _ (sub ty)
    convert sub tx using 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show a = b by linarith]
    ring
  · by_contra! h
    have ha : a = 1 := by linarith [hx.bounds.2, hy.bounds.1]
    have hb : b = 0 := by linarith [hx.bounds.2, hy.bounds.1]
    apply neg
    apply sub
    convert closed _ (slice (by linarith)) _ ty using 1
    rw [hx.full ha, hb]
    funext i
    simp only [mid, Pi.sub_apply]
    ring

#print axioms strict_mass
#print axioms Mix.outside
end E949


