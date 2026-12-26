module

public import FourTermBound.DVMenuGrid
public import FourTermBound.DVLeftBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

namespace Menu
variable {x r H y : ℝ} {M : ℕ}


open DQ
variable {q k : ℕ}


abbrev Key (d k : ℕ) := (Pt d × Pt k) × ℕ × Pt d × Pt k

def keys (d k : ℕ) (H : ℝ) : Finset (Key d k) :=
  let u := cube d (pieces H)
  let v := cube k (pieces H)
  (u ×ˢ v) ×ˢ range (pieces H) ×ˢ u ×ˢ v

def encode (H : ℝ) (g : Vec d × Vec k) (q : ℕ) (u : Pt d) (v : Pt k) : Key d k :=
  ((snap H g.1,snap H g.2),q,rems (q^2) u,rems (q^2) v)

def read (F : Test d k) (H : ℝ) (j : Key d k) (m : Vec d × Vec k) :=
  Response F (F.G.prod (point H j.1.1,point H j.1.2) m) j.2.1 j.2.2.1 j.2.2.2

lemma encode_mem (hh : 100 ≤ H) {g : Vec d × Vec k}
    (hg : Bounded g.1 (exp H)) (hz : Bounded g.2 (exp H))
    (hq : 0 < q) (he : (q:ℝ) ≤ exp H) (u : Pt d) (v : Pt k) :
    encode H g q u v ∈ keys d k H := by
  have ht := period hh he
  simp only [encode,keys,mem_product,mem_range]
  exact ⟨⟨snap_mem hh hg,snap_mem hh hz⟩,
    (Nat.le_self_pow (by decide) q).trans_lt ht,rems_in_grid hq ht u,rems_in_grid hq ht v⟩

lemma read_bound (F : Test d k) (H : ℝ) (j : Key d k) (m : Vec d × Vec k) :
    0 ≤ read F H j m ∧ read F H j m ≤ 1 := F.cap _ _

lemma num_keys (d k : ℕ) (H : ℝ) :
    (keys d k H).card = pieces H^(d+k+(1+(d+k))) := by
  simp only [keys,card_product,card_range,cube_card,pow_add,pow_one,mul_assoc]

lemma key_bound (h : Budget x H b) (hd : (d:ℝ) ≤ x) (hk : (k:ℝ) ≤ x) :
    ((keys d k H).card:ℝ) ≤ exp (505*H*x) := by
  have hp : 0 < (pieces H:ℝ) := by exact_mod_cast
    (show 0 < pieces H from lt_of_lt_of_le (by decide) h.many)
  have hl : log (pieces H:ℝ) ≤ 101*H := by
    have hu := (ceil_log (show 1 ≤ 100*H by linarith only [h.large])).2
    unfold pieces
    linarith only [hu,h.large]
  have hm : ((d+k+(1+(d+k)):ℕ):ℝ) ≤ 5*x := by push_cast;linarith only [hd,hk,h.big]
  rw [num_keys,Nat.cast_pow,← exp_log hp,← exp_nat_mul,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hm (by linarith only [h.large] : 0 ≤ 101*H)).trans_eq (by ring))

end Menu
end DN
end FourTerm
