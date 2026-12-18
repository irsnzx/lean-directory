import LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  have takeN_spec : ∀ {w : Nat} {bs kk r : Bytes}, takeN w bs = some (kk, r) →
      kk.length = w ∧ bs = kk ++ r := by
    intro w bs kk r ht
    unfold takeN at ht
    split at ht
    · rename_i hw
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨List.length_take_of_le hw, (List.take_append_drop w bs).symm⟩
    · cases ht
  have decLE_lt : ∀ kk : Bytes, decLE kk < 256 ^ kk.length := by
    intro kk
    induction kk with
    | nil => simp [decLE]
    | cons b bs ih =>
      simp only [decLE, List.length_cons, Nat.pow_succ]
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      have h2 : 256 * decLE bs < 256 * 256 ^ bs.length :=
        (Nat.mul_lt_mul_left (show 0 < 256 by decide)).mpr ih
      have h3 : 256 ^ bs.length * 256 = 256 * 256 ^ bs.length := Nat.mul_comm _ _
      omega
  have encLE_decLE : ∀ (w : Nat) (kk : Bytes), kk.length = w → encLE w (decLE kk) = kk := by
    intro w
    induction w with
    | zero =>
      intro kk hk
      cases kk with
      | nil => rfl
      | cons b bs => simp at hk
    | succ w ih =>
      intro kk hk
      cases kk with
      | nil => simp at hk
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hk
        have hb : b.toNat < 256 := UInt8.toNat_lt b
        have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
        have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
        simp only [decLE, encLE, hmod, hdiv, ih bs hk]
        congr 1
        simp
  have readLE_spec : ∀ {w : Nat} {bs r : Bytes} {n : Nat}, readLE w bs = some (n, r) →
      n < 256 ^ w ∧ bs = encLE w n ++ r := by
    intro w bs r n hr
    unfold readLE at hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨kk, r'⟩, ht, h2⟩ := hr
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨hlen, hbs⟩ := takeN_spec ht
    constructor
    · have hlt := decLE_lt kk
      rw [hlen] at hlt
      exact hlt
    · rw [hbs, encLE_decLE w kk hlen]
  have done_spec : ∀ {α : Type} {a o : α} {r : Bytes}, done a r = some o → r = [] ∧ a = o := by
    intro α a o r hd
    unfold done at hd
    split at hd
    · rename_i hr
      simp only [Option.some.injEq] at hd
      exact ⟨hr, hd⟩
    · cases hd
  have optKey_spec : ∀ {bs r : Bytes} {ko : Option Pubkey}, decodeOptKey bs = some (ko, r) →
      (ko = none ∧ bs = 0 :: r) ∨
        ∃ key, ko = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
    intro bs r ko hk
    cases bs with
    | nil => simp [decodeOptKey] at hk
    | cons b bs =>
      by_cases hb0 : b = 0
      · subst hb0
        simp only [decodeOptKey, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact Or.inl ⟨rfl, rfl⟩
      · by_cases hb1 : b = 1
        · subst hb1
          simp only [decodeOptKey, Option.map_eq_some_iff] at hk
          obtain ⟨⟨key, r'⟩, ht, h2⟩ := hk
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hlen, hbs⟩ := takeN_spec ht
          exact Or.inr ⟨key, rfl, hlen, by rw [hbs]⟩
        · simp [decodeOptKey, hb0, hb1] at hk
  have h256_1 : (256 : Nat) ^ 1 = 2 ^ 8 := by decide
  have h256_4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have h256_8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  cases k with
  | system =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeSystem] at h
    | cons b1 d1 =>
      by_cases hb1 : b1 = 2
      · subst hb1
        cases d1 with
        | nil => simp [decodeSystem] at h
        | cons b2 d2 =>
          by_cases hb2 : b2 = 0
          · subst hb2
            cases d2 with
            | nil => simp [decodeSystem] at h
            | cons b3 d3 =>
              by_cases hb3 : b3 = 0
              · subst hb3
                cases d3 with
                | nil => simp [decodeSystem] at h
                | cons b4 r =>
                  by_cases hb4 : b4 = 0
                  · subst hb4
                    simp only [decodeSystem, bind, Option.bind_eq_some_iff] at h
                    obtain ⟨⟨n, r1⟩, h1, hdone⟩ := h
                    obtain ⟨hn, hr⟩ := readLE_spec h1
                    obtain ⟨hr1, hop⟩ := done_spec hdone
                    subst hr1
                    subst hop
                    refine ⟨by simp [Op.kind], ?_, ?_⟩
                    · simp only [Op.WellFormed]
                      omega
                    · simp [encodeOp, hr]
                  · simp [decodeSystem, hb4] at h
              · simp [decodeSystem, hb3] at h
          · simp [decodeSystem, hb2] at h
      · simp [decodeSystem, hb1] at h
  | token =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeToken] at h
    | cons b r =>
      by_cases hb3 : b = 3
      · subst hb3
        simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨a, r1⟩, h1, hdone⟩ := h
        obtain ⟨ha, hr⟩ := readLE_spec h1
        obtain ⟨hr1, hop⟩ := done_spec hdone
        subst hr1
        subst hop
        refine ⟨by simp [Op.kind], ?_, ?_⟩
        · simp only [Op.WellFormed]
          omega
        · simp [encodeOp, hr]
      · by_cases hb12 : b = 12
        · subst hb12
          simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨a, r1⟩, h1, ⟨dc, r2⟩, h2, hdone⟩ := h
          obtain ⟨ha, hr⟩ := readLE_spec h1
          obtain ⟨hdc, hr1⟩ := readLE_spec h2
          obtain ⟨hr2, hop⟩ := done_spec hdone
          subst hr2
          subst hop
          refine ⟨by simp [Op.kind], ?_, ?_⟩
          · simp only [Op.WellFormed]
            exact ⟨by omega, by omega⟩
          · simp only [encodeOp]
            change r1 = encLE 1 dc ++ [] at hr1
            simp [hr, hr1]
        · by_cases hb4 : b = 4
          · subst hb4
            simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨a, r1⟩, h1, hdone⟩ := h
            obtain ⟨ha, hr⟩ := readLE_spec h1
            obtain ⟨hr1, hop⟩ := done_spec hdone
            subst hr1
            subst hop
            refine ⟨by simp [Op.kind], ?_, ?_⟩
            · simp only [Op.WellFormed]
              omega
            · simp [encodeOp, hr]
          · by_cases hb13 : b = 13
            · subst hb13
              simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
              obtain ⟨⟨a, r1⟩, h1, ⟨dc, r2⟩, h2, hdone⟩ := h
              obtain ⟨ha, hr⟩ := readLE_spec h1
              obtain ⟨hdc, hr1⟩ := readLE_spec h2
              obtain ⟨hr2, hop⟩ := done_spec hdone
              subst hr2
              subst hop
              refine ⟨by simp [Op.kind], ?_, ?_⟩
              · simp only [Op.WellFormed]
                exact ⟨by omega, by omega⟩
              · simp only [encodeOp]
                change r1 = encLE 1 dc ++ [] at hr1
                simp [hr, hr1]
            · by_cases hb6 : b = 6
              · subst hb6
                simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
                obtain ⟨⟨t, r1⟩, h1, ⟨ko, r2⟩, h2, hdone⟩ := h
                obtain ⟨ht, hr⟩ := readLE_spec h1
                obtain ⟨hr2, hop⟩ := done_spec hdone
                subst hr2
                subst hop
                cases optKey_spec h2 with
                | inl hko =>
                  obtain ⟨rfl, hr1⟩ := hko
                  refine ⟨by simp [Op.kind], ?_, ?_⟩
                  · simp only [Op.WellFormed]
                    exact ⟨by omega, fun key hk => by cases hk⟩
                  · simp only [encodeOp]
                    change r1 = 0 :: [] at hr1
                    simp [hr, hr1]
                | inr hko =>
                  obtain ⟨key, rfl, hkey, hr1⟩ := hko
                  refine ⟨by simp [Op.kind], ?_, ?_⟩
                  · simp only [Op.WellFormed]
                    refine ⟨by omega, ?_⟩
                    intro key' hk
                    cases hk
                    exact hkey
                  · simp only [encodeOp]
                    change r1 = 1 :: (key ++ []) at hr1
                    simp [hr, hr1]
              · by_cases hb9 : b = 9
                · subst hb9
                  simp only [decodeToken] at h
                  obtain ⟨hr, hop⟩ := done_spec h
                  subst hr
                  subst hop
                  refine ⟨by simp [Op.kind], by simp [Op.WellFormed], by simp [encodeOp]⟩
                · by_cases hb8 : b = 8
                  · subst hb8
                    simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
                    obtain ⟨⟨a, r1⟩, h1, hdone⟩ := h
                    obtain ⟨ha, hr⟩ := readLE_spec h1
                    obtain ⟨hr1, hop⟩ := done_spec hdone
                    subst hr1
                    subst hop
                    refine ⟨by simp [Op.kind], ?_, ?_⟩
                    · simp only [Op.WellFormed]
                      omega
                    · simp [encodeOp, hr]
                  · by_cases hb15 : b = 15
                    · subst hb15
                      simp only [decodeToken, bind, Option.bind_eq_some_iff] at h
                      obtain ⟨⟨a, r1⟩, h1, ⟨dc, r2⟩, h2, hdone⟩ := h
                      obtain ⟨ha, hr⟩ := readLE_spec h1
                      obtain ⟨hdc, hr1⟩ := readLE_spec h2
                      obtain ⟨hr2, hop⟩ := done_spec hdone
                      subst hr2
                      subst hop
                      refine ⟨by simp [Op.kind], ?_, ?_⟩
                      · simp only [Op.WellFormed]
                        exact ⟨by omega, by omega⟩
                      · simp only [encodeOp]
                        change r1 = encLE 1 dc ++ [] at hr1
                        simp [hr, hr1]
                    · simp [decodeToken, hb3, hb12, hb4, hb13, hb6, hb9, hb8, hb15] at h
  | computeBudget =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeComputeBudget] at h
    | cons b r =>
      by_cases hb2 : b = 2
      · subst hb2
        simp only [decodeComputeBudget, bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨u, r1⟩, h1, hdone⟩ := h
        obtain ⟨hu, hr⟩ := readLE_spec h1
        obtain ⟨hr1, hop⟩ := done_spec hdone
        subst hr1
        subst hop
        refine ⟨by simp [Op.kind], ?_, ?_⟩
        · simp only [Op.WellFormed]
          omega
        · simp [encodeOp, hr]
      · by_cases hb3 : b = 3
        · subst hb3
          simp only [decodeComputeBudget, bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨p, r1⟩, h1, hdone⟩ := h
          obtain ⟨hp, hr⟩ := readLE_spec h1
          obtain ⟨hr1, hop⟩ := done_spec hdone
          subst hr1
          subst hop
          refine ⟨by simp [Op.kind], ?_, ?_⟩
          · simp only [Op.WellFormed]
            omega
          · simp [encodeOp, hr]
        · simp [decodeComputeBudget, hb2, hb3] at h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    cases d with
    | nil => simp [decodeEsc] at he
    | cons b r =>
      by_cases hb0 : b = 0
      · subst hb0
        simp only [decodeEsc, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨a, r1⟩, h1, hdone⟩ := he
        obtain ⟨ha, hr⟩ := takeN_spec h1
        obtain ⟨hr1, hop⟩ := done_spec hdone
        subst hr1
        subst hop
        refine ⟨by simp [Op.kind], ?_, ?_⟩
        · simp only [Op.WellFormed]
          exact ha
        · simp [encodeOp, hr]
      · by_cases hb1 : b = 1
        · subst hb1
          simp only [decodeEsc, bind, Option.bind_eq_some_iff] at he
          obtain ⟨⟨a, r1⟩, h1, hdone⟩ := he
          obtain ⟨ha, hr⟩ := takeN_spec h1
          obtain ⟨hr1, hop⟩ := done_spec hdone
          subst hr1
          subst hop
          refine ⟨by simp [Op.kind], ?_, ?_⟩
          · simp only [Op.WellFormed]
            exact ha
          · simp [encodeOp, hr]
        · by_cases hb2 : b = 2
          · subst hb2
            simp only [decodeEsc, bind, Option.bind_eq_some_iff] at he
            obtain ⟨⟨ph, r1⟩, hph, ⟨pay, r2⟩, hpay, ⟨salt, r3⟩, hsalt, ⟨n, r4⟩, hn,
              ⟨proof, r5⟩, hproof, ⟨pv, r6⟩, hpv, hdone⟩ := he
            obtain ⟨hphl, hr⟩ := takeN_spec hph
            obtain ⟨hpayl, hr1⟩ := takeN_spec hpay
            obtain ⟨hsaltl, hr2⟩ := takeN_spec hsalt
            obtain ⟨hnb, hr3⟩ := readLE_spec hn
            obtain ⟨hproofl, hr4⟩ := takeN_spec hproof
            obtain ⟨hpvl, hr5⟩ := takeN_spec hpv
            obtain ⟨hr6, hop⟩ := done_spec hdone
            subst hr6
            subst hop
            refine ⟨by simp [Op.kind], ?_, ?_⟩
            · simp only [Op.WellFormed]
              exact ⟨hphl, hpayl, hsaltl, by omega, hpvl⟩
            · simp only [encodeOp]
              change r1 = pay ++ r2 at hr1
              change r2 = salt ++ r3 at hr2
              change r3 = encLE 4 n ++ r4 at hr3
              change r4 = proof ++ r5 at hr4
              change r5 = pv ++ [] at hr5
              change proof.length = n at hproofl
              simp [hr, hr1, hr2, hr3, hr4, hr5, hproofl]
          · by_cases hb3 : b = 3
            · subst hb3
              cases r with
              | nil =>
                simp only [decodeEsc, Option.some.injEq] at he
                subst he
                refine ⟨by simp [Op.kind], by simp [Op.WellFormed], by simp [encodeOp]⟩
              | cons x xs => simp [decodeEsc] at he
            · by_cases hb4 : b = 4
              · subst hb4
                cases r with
                | nil =>
                  simp only [decodeEsc, Option.some.injEq] at he
                  subst he
                  refine ⟨by simp [Op.kind], by simp [Op.WellFormed], by simp [encodeOp]⟩
                | cons x xs => simp [decodeEsc] at he
              · by_cases hb5 : b = 5
                · subst hb5
                  simp only [decodeEsc, bind, Option.bind_eq_some_iff] at he
                  obtain ⟨⟨a, r1⟩, h1, hdone⟩ := he
                  obtain ⟨ha, hr⟩ := takeN_spec h1
                  obtain ⟨hr1, hop⟩ := done_spec hdone
                  subst hr1
                  subst hop
                  refine ⟨by simp [Op.kind], ?_, ?_⟩
                  · simp only [Op.WellFormed]
                    exact ha
                  · simp [encodeOp, hr]
                · cases r with
                  | nil => simp [decodeEsc, hb0, hb1, hb2, hb3, hb4, hb5] at he
                  | cons x xs => simp [decodeEsc, hb0, hb1, hb2, hb5] at he
  | ata =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeAta] at h
    | cons b r =>
      by_cases hb : b = 1
      · subst hb
        cases r with
        | nil =>
          simp only [decodeAta, Option.some.injEq] at h
          subst h
          refine ⟨by simp [Op.kind], by simp [Op.WellFormed], by simp [encodeOp]⟩
        | cons x xs => simp [decodeAta] at h
      · cases r with
        | nil => simp [decodeAta, hb] at h
        | cons x xs => simp [decodeAta] at h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    refine ⟨by simp [Op.kind], by simp [Op.WellFormed], by simp [encodeOp]⟩
