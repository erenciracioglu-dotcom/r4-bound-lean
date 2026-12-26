module

public import FourTermBound.DVPairFiber

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

def multiples (N d : ℕ) := (band (N/d)).image (fun x => (d:ℤ)*x)
def both (N d : ℕ) := multiples N d ×ˢ multiples N d
def exceptional (N k : ℕ) :=
  (band (N/k) ×ˢ band N) ∪ (Ico k N).biUnion (fun i => both N (i+1))

lemma band_abs {x : ℤ} : x ∈ band N ↔ x.natAbs ≤ N := by
  rw [in_band,← Int.natCast_natAbs,Int.ofNat_le]

lemma multiple_mem {x : ℤ} (hd : 0 < d) (hx : x ∈ band N) (he : (d:ℤ) ∣ x) :
    x ∈ multiples N d := by
  obtain ⟨y,rfl⟩ := he
  refine mem_image.mpr ⟨y,?_,rfl⟩
  rw [band_abs,Nat.le_div_iff_mul_le hd,mul_comm]
  simpa only [band_abs,Int.natAbs_mul,Int.natAbs_natCast] using hx

lemma exceptional_mem (hn : 0 < N) (hk : 0 < k) (hz : z ∈ square N)
    (h : ¬ primitive N k z) : z ∈ exceptional N k := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  apply mem_union.mpr
  by_cases ha : N ≤ z.1.natAbs*k
  · have hd : k < z.1.gcd z.2 := lt_of_not_ge fun hg => h ⟨ha,hg⟩
    have hp : 0 < z.1.natAbs := Nat.pos_of_ne_zero fun h' => by
      rw [h',zero_mul] at ha
      omega
    have hl : z.1.gcd z.2 ≤ N :=
      (Nat.le_of_dvd hp (show z.1.gcd z.2 ∣ z.1.natAbs by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
          (Int.gcd_dvd_left z.1 z.2))).trans (band_abs.mp hx)
    right
    apply mem_biUnion.mpr
    refine ⟨z.1.gcd z.2 - 1,mem_Ico.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z.1.gcd z.2)]
    exact mem_product.mpr ⟨multiple_mem (by omega) hx (Int.gcd_dvd_left _ _),
      multiple_mem (by omega) hy (Int.gcd_dvd_right _ _)⟩
  left
  exact mem_product.mpr ⟨band_abs.mpr ((Nat.le_div_iff_mul_le hk).mpr (le_of_not_ge ha)),hy⟩

lemma band_cap (hd : d ≤ N) :
    ((band (N/d)).card:ℝ)*d ≤ 3*(N:ℝ) := by
  rw [band_size]
  exact_mod_cast (show (2*(N/d)+1)*d ≤ 3*N by
    rw [add_mul,one_mul,mul_assoc]
    have hu := Nat.div_mul_le_self N d
    omega)

lemma both_cap (hd : 0 < d) (hn : d ≤ N) :
    ((both N d).card:ℝ) ≤ (3*(N:ℝ)/d)^2 := by
  have he : ((multiples N d).card:ℝ) ≤ 3*(N:ℝ)/d :=
    (Nat.cast_le.mpr card_image_le).trans ((le_div_iff₀ (by positivity :
      (0:ℝ) < d)).mpr (band_cap hn))
  rw [both,card_product,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) he

end DG
end FourTerm
