import Q473Plus.Lie.AlongStable
namespace Q473Plus.Lie.Nearby
open Matrix
variable {R V : Type} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V] {r d : ℕ}

def Sandwich (S : Set (Matrix (Fin d) (Fin d) R))
    (U : Subgroup (Matrix (Fin d) (Fin d) R)ˣ) (q : R) (n b r : ℕ) : Prop :=
  ∀ W : AddSubgroup (Fin r → Fin d → R),
    (∀ x : Fin r → Fin d → R, q^n • x ∈ W) →
    (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
    ∃ f : Fin r → Fin r → Matrix (Fin d) (Fin d) R,
      (∀ k l, f k l ∈ S) ∧ (∀ y, act f y ∈ W) ∧
      ∀ x ∈ W, ∃ y, ∀ k i, q^n ∣ act f y k i - q^b * x k i

theorem sandwich_exclude (j : R →+* V) (β : Fin r → V)
    (q : R) (a b n : ℕ) (hn : a+b < n) (hp : j q ≠ 0) (hnp : ¬ IsUnit (j q))
    (S : Set (Matrix (Fin d) (Fin d) R)) (U : Subgroup (Matrix (Fin d) (Fin d) R)ˣ)
    (sand : Sandwich S U q n b r)
    (δ : V) (hδ : δ^2 ∣ (j q)^a) (P Q : Matrix (Fin d) (Fin d) V)
    (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ f : Fin r → Fin r → Matrix (Fin d) (Fin d) R,
      (∀ k l, f k l ∈ S) → ∀ l, Repeated (P * columnBlock j β f l * Q))
    (w : Fin d → V) (i : Fin d) (hi : w i = 1)
    (x : Fin r → Fin d → R) (hx : flat j β x = w)
    (near : ∀ g ∈ U, ∃ B : Matrix (Fin d) (Fin d) R,
      (∀ i k, q^n ∣ g.val i k - B i k) ∧ ∃ z : V, B.map j *ᵥ w = z • w) : False := by
  obtain ⟨f,hf,inside,onto⟩ := sand (alongGroup j β (q^n) w) (by
    intro y
    refine ⟨0,fun l => ?_⟩
    rw [mul_zero,sub_zero,flat]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    exact map_dvd j (dvd_mul_right _ (y k l))) (by
    intro g hg y hy
    obtain ⟨B,hr,z,hz⟩ := near g hg
    exact along_stable j β _ w g.val B hr z hz y hy)
  obtain ⟨y,hy⟩ := onto x ⟨1,by simp [hx]⟩
  have h := along_dvd j β (j (q^n)) δ w f inside P Q inv (rep f hf) y i
  have hc := flat_congr j β (q^n) (act f y) (q^b • x) hy i
  have e : flat j β (q^b • x) i = (j q)^b := by
    calc
      _ = (j q)^b * flat j β x i := by
        simp only [flat,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by rw [hx,hi,mul_one]
  rw [e,map_pow] at hc
  rw [map_pow] at h
  exact depth_contradiction _ _ _ a b n hn hp hnp hδ h hc
end Q473Plus.Lie.Nearby
