import Q473Plus.Lie.Expression
import Q473Plus.Lie.Normalize
namespace Q473Plus.Lie.Greenberg
open Polynomial

variable {A : Type} [CommRing A] [DecidableEq A] [DecidableEq A[X]]

noncomputable def liftedList (F : Finset A) (M : A[X]) : Finset A[X] :=
  insert M (F.image C)

theorem specialize_error {S : Type*} [CommRing S]
    (F : Finset A) (M : A[X]) (e : A →+* S) (z π : S)
    (root : eval₂ e z M = 0) (k : ℕ) (deep : ∀ a ∈ F, π^k ∣ e a)
    (g : A[X]) (u : Expression A[X]) (hu : u.value (liftedList F M) = g) :
    π^k ∣ eval₂ e z g := by
  rw [← hu]
  apply Expression.deep _ (eval₂RingHom e z)
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · change π^k ∣ eval₂ e z _
    rw [root]
    exact dvd_zero _
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rw [coe_eval₂RingHom,eval₂_C]
  exact deep _ hb

theorem specialize_chart {S : Type*} [CommRing S]
    (F : Finset A) (M : A[X]) (e : A →+* S) (z π : S)
    (unit : ∀ w, IsUnit (1+π*w))
    (root : eval₂ e z M = 0) {s : ℕ} (hs : 0 < s)
    (deep : ∀ a ∈ F, π^(12*s) ∣ e a)
    (q : A) (hq : e q ∣ π^s)
    (a b : A[X]) (u : Expression A[X])
    (hu : u.value (liftedList F M) = a*b - (C q)^2)
    {ι : Type*} (err : ι → A[X]) (v : ι → Expression A[X])
    (hv : ∀ i, (v i).value (liftedList F M) = err i) :
    ∃ δ, π^s = e q*δ ∧ δ*eval₂ e z a ∣ π^(2*s) ∧
      ∀ i, π^(12*s) ∣ δ^2*eval₂ e z (err i) := by
  have h := specialize_error F M e z π root _ deep _ u hu
  change π^(12*s) ∣ eval₂RingHom e z (a*b - (C q)^2) at h
  simp only [map_sub,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_sub,eval₂_mul,
    eval₂_pow] at h
  exact chart_scale π unit hs hq h (fun i => eval₂ e z (err i))
    (fun i => specialize_error F M e z π root _ deep _ _ (hv i))

end Q473Plus.Lie.Greenberg
