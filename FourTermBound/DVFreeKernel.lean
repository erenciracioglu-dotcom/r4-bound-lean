module

public import FourTermBound.DVPrimitive

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {ι : Type}

lemma free_kernel_set (hp : p.Prime) (e : ℕ) (L : ι → Pt m)
    (T : Finset ι) (h : n + T.card ≤ m) :
    ∃ V : Fin n → Pt m, Independent p V ∧
      ∀ j i, i ∈ T → ((p^e:ℕ):ℤ) ∣ pairing (V j) (L i) := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    rw [card_empty,add_zero] at h
    exact ⟨_,axes_free _ (Fin.castLE_injective h),fun j i hi => False.elim (notMem_empty _ hi)⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨V,hV,hj⟩ := ih (n:=n+1) (by omega)
    obtain ⟨B,hB,hk⟩ := drop_row hp e (fun j => pairing (V j) (L i))
    refine ⟨_,hV.comp hB,fun j r hr => ?_⟩
    rw [pairing_combine]
    rcases mem_insert.mp hr with rfl | hh
    · exact hk j
    · exact dvd_sum fun b _ => dvd_mul_of_dvd_right (hj b r hh) _

theorem free_kernel [Fintype ι] (hp : p.Prime) (e : ℕ) (L : ι → Pt m)
    (h : n + Fintype.card ι ≤ m) :
    ∃ V : Fin n → Pt m, Independent p V ∧ ∀ j, Vanish (p^e) L (V j) := by
  obtain ⟨V,hV,hj⟩ := free_kernel_set hp e L univ (n:=n) (by rwa [card_univ])
  exact ⟨V,hV,fun j i => hj j i (mem_univ i)⟩

theorem Independent.onto (hp : 0 < p) {V : Fin n → Pt m} (h : Independent p V) :
    Onto V p := by
  intro z
  by_contra hn
  obtain ⟨b,hb,ht⟩ := separate hp hn
  apply ht
  apply pairing_div
  apply h
  rw [Matches.zero_iff]
  intro i
  have hi := hb i
  rw [pairing_comm] at hi
  exact hi

lemma pair_linear (V : Fin n → Pt m) (x : Pt m) (c : Pt n) :
    pairing (combine V c) x = pairing c (linear V x) := pairing_combine _ _ _

def restrictForm (F : Form m) (V : Fin n → Pt m) : Form n :=
  fun i j => pairing (V i) (linear F (V j))

lemma restrict_value (F : Form m) (V : Fin n → Pt m) (c : Pt n) :
    value (restrictForm F V) c = value F (combine V c) := by
  rw [value,value,linear_combine,pairing_combine]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_comm (V i),pairing_combine]
  simp only [linear,restrictForm]
  congr 1
  exact sum_congr rfl fun j _ => by rw [pairing_comm,mul_comm]

end CY
end FourTerm
