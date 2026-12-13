import GapsSieveCRTBase
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}

theorem crtEntry_mod {p q : ℕ} (hp : p ∣ q) (h n : ℕ) :
    crtEntry p h ((n%q)%p) = crtEntry p h n := by
  have hm : ((n%q)%p + h) ≡ (n+h) [MOD p] := by
    apply Nat.ModEq.add_right
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).of_dvd hp)
  simp only [crtEntry, hm.dvd_iff (dvd_refl p)]

theorem crt_expand {q : ℕ} (H d : Fin K → ℕ) (n : ℕ)
    (nz : ∀ i, d i ≠ 0) (hq : q ≠ 0)
    (sub : ∀ p, p.Prime → ∀ i, p ∣ d i → p ∣ q) :
    (∏ p ∈ q.primeFactors, ∏ i ∈ crtIndices d p, crtEntry p (H i) ((n%q)%p)) =
      crtFactor H d n := by
  simp only [crtIndices,prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  have e : q.primeFactors.filter (fun p => p ∣ d i) = (d i).primeFactors := by
    ext p
    rw [mem_filter,Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨a,_,_⟩,b⟩ => ⟨a,b,nz i⟩,fun ⟨a,b,_⟩ => ⟨⟨a,sub p a i b,hq⟩,b⟩⟩
  rw [e]
  apply prod_congr rfl
  intro p hp
  exact crtEntry_mod (sub p (Nat.mem_primeFactors.mp hp).1 i (Nat.mem_primeFactors.mp hp).2.1) _ _

theorem crt_active_iff {q : ℕ} (hq : q ≠ 0) (a : Option ℕ) (n : ℕ) :
    (∀ p ∈ q.primeFactors, ∀ h ∈ a, ¬ p ∣ ((n%q)%p)+h) ↔
      ∀ h ∈ a, (n%q+h).Coprime q := by
  constructor
  · intro good h hh
    by_contra hc
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    apply good p (Nat.mem_primeFactors.mpr ⟨hp,h2,hq⟩) h hh
    exact (((Nat.mod_modEq (n%q) p).add_right h).dvd_iff (dvd_refl p)).mpr h1
  · intro good p hp h hh hd
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,prime,(((Nat.mod_modEq (n%q) p).add_right h).dvd_iff (dvd_refl p)).mp hd,dv⟩) (good h hh)

#print axioms crt_expand
end
end Gaps.Sieve
