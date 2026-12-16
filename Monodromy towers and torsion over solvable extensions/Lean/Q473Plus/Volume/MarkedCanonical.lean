import Q473Plus.Volume.CrossingExtension

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [IsDomain S] {d : ℕ}

theorem canonical_marked_extension [Algebra ℂ S] [IsLocalRing S]
    (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (hm : ∀ j, IsLocalRing.residue S (z j) = 0)
    (hw : (Matrix.of fun i j => (w i j : ℤ)).det ≠ 0)
    (s : Finset (Fin d))
    (smooth : ∀ j ∉ s, toricCoordinates w z (fun k => ↑(u k)) j = z j)
    (hp : ∀ j ∈ s, Prime (z j))
    (m : ℕ) (b a : S) (ray : Fin d → Ray) {ε : ℚ} (hε : 0 ≤ ε)
    (C : ∀ j ∈ s, MonomialChart (ray j) m ε (z j) b)
    (ha : ∀ j ∈ s, (ray j).marked ε → ∃ x : S, z j ∣ x ∧ x ^ m ∣ a) :
    (∏ i ∈ s, toricCoordinates w z (fun k => ↑(u k)) i) ^ m ∣
      (Matrix.of fun i j => D j (toricCoordinates w z (fun k => ↑(u k)) i)).det ^ m * (b * a) := by
  apply canonical_crossing_extension D w z u hz ho hm hw s smooth hp
  intro j hj
  let V := C j hj
  obtain ⟨k, hk, hd⟩ := fixed_part_from_coordinates (ray j) V.v V.e m V.n V.p ε
    V.hlen V.he V.hn V.hp (z j) V.y b V.coord V.unit V.hc V.hy V.hb
  exact local_extension (ray j) hε m k (z j) b a hk hd (ha j hj)

end Q473Plus.Volume.Cartier
