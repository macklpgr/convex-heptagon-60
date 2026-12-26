#!/usr/bin/env python3
"""Count obligations in the formal cut universe. No SAT or network access."""
import csv
import itertools
import random
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def diagrams(limit, width):
    words = [''.join(reversed(a)) for a in
             itertools.combinations_with_replacement('01234'[:limit+1], width)]
    return sorted(words, key=lambda d: (sum(map(int, d)), d))


def transpose(d):
    return ''.join(str(sum(x >= k for x in d)) for k in '1234')


T = [d for d in diagrams(4, 4) if d[0] != '4' or d[-1] == '0']
S = [d for d in T if d[0] != '4' and d[-1] == '0']
D = S[2:]
BIT = {d: 1 << i for i, d in enumerate(D)}
N = 1 << len(D)
FIRST = {d: i for i, d in enumerate(S, 2)}
TERM = {d: i for i, d in enumerate(T, 2) if d in S}
require((len(T), len(S), D[0], S[:2]) == (50, 20, '1100', ['0000', '1000']), 'diagrams')
require(all(transpose(d) in S and transpose(transpose(d)) == d for d in S), 'transpose')


def mask(names):
    return sum(BIT[d] for d in names)


def names(m):
    return ','.join(d for d in D if BIT[d] & m) or '-'


def extend(m, free):
    """All completions of an unused set m, projected to the 18 small names."""
    sub = free
    while True:
        yield m | sub
        if not sub:
            break
        sub = (sub - 1) & free


def opened(m, orientation):
    if m.bit_count() != 4 or orientation == 'all fixed':
        return 0
    if orientation == 'largest':
        return (m & -m) - 1
    if orientation == 'smallest':
        return N - (1 << m.bit_length())
    raise ValueError('cut')


def positions():
    # Recovered independently from the last shuffled entry and the observed labels.
    a = [mask(c) for k in (4, 3, 2) for c in itertools.combinations(D, k)]
    random.Random(20261225).shuffle(a)
    a.extend(BIT.values())
    require(len(set(a)) == len(a) == 4047, 'position bijection')
    return a


POS = positions()
OUT_FIELDS = 'position group missing cut open part author encoding sha256 steps checker evidence'
PIECE_FIELDS = 'group number unused cover units sha256 solved steps'
LENGTHS = dict(first=622, **{'43': 4243, '44': 816, '45': 153, '46': 18, '47': 1, '25': 1})


def read(file, fields):
    with open(file, encoding='utf8', newline='') as f:
        lines = csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE)
        cols = fields.split()
        require(next(lines, []) == cols, 'unexpected header in ' + str(file))
        return [dict(zip(cols, line)) if len(line) == len(cols) else {} for line in lines]


def literals(s):
    if s == '-':
        return ()
    require(re.fullmatch(r'-?[1-9][0-9]*(,-?[1-9][0-9]*)*', s), 'unit syntax')
    return tuple(map(int, s.split(',')))


def decode(group, units, unused):
    """Derive constraints from DIMACS literals. Check the text separately."""
    if group in ('25', '47'):
        require(not units and unused == '-', 'uncut')
        return None, None, 'uncut', 0
    first = group == 'first'
    lookup = {v: d for d, v in (FIRST if first else TERM).items()}
    words = [lookup[abs(i)] for i in units]
    require(len(words) == len(set(words)), 'repeated variable')
    absent = [d for d, i in zip(words, units) if i < 0]
    printed = [d[:-1] for d in absent] if first else absent
    require(','.join(printed) == unused, 'unused disagrees with units')
    if first:
        require(words == S and len(absent) == 3, 'first side')
        return frozenset(absent), None, 'first', 0
    require(units[:2] == (2, 3), 'T4')
    m = mask(absent)
    free = mask(set(S) - set(words))
    if group != '43':
        require(words == S and len(absent) == 47-int(group), 'exact count')
        return m, free, 'fixed', 0
    require(len(absent) >= 4, 'fewer than four holes')
    order = words[2:]
    if order == D[:len(order)]:
        cut = 'smallest'
    else:
        require(order == D[::-1][:len(order)], 'not a cut prefix')
        cut = 'largest'
    extra = len(order) - 1 - order.index(absent[3])
    require(extra % 2 == 0, 'incomplete pair')
    return m, free, cut, extra // 2


def check_pieces(rows):
    """Independent of all outside rows. Check selected rows and also all rows."""
    flags, seen, all_first, used_first = [], set(), Counter(), Counter()
    any_count, count = [0]*N, [0]*N
    recovery = defaultdict(list)
    hashes = defaultdict(set)
    details = Counter()
    for line, r in enumerate(rows, 2):
        try:
            g, num = r['group'], int(r['number'])
            require(1 <= num <= LENGTHS[g] and (g, num) not in seen, 'index')
            require(r['cover'] in ('yes', 'no'), 'cover')
            require(re.fullmatch('[0-9a-f]{64}', r['sha256']) and
                    re.fullmatch('[0-9a-f]{8}', r['solved']) and int(r['steps']) > 0, 'metadata')
            units = literals(r['units'])
            m, free, cut, level = decode(g, units, r['unused'])
            selected = r['cover'] == 'yes'
            seen.add((g, num))
            details[g, cut, level, selected] += 1
            if g == 'first':
                for a in {m, frozenset(map(transpose, m))}:
                    all_first[a] += 1
                    used_first[a] += selected
            elif g == '25':
                require(selected, 'missing c26')
            elif g == '47':
                any_count[0] += 1
                count[0] += selected
            else:
                hashes[g, m, free].add(r['sha256'])
                for a in extend(m, free):
                    any_count[a] += 1
                    count[a] += selected
                # Either unit order can encode the same singleton root at
                # both endpoints. Keep those in both tree reconstructions.
                if g == '43' and (cut == 'largest' or (not free and not opened(m, 'largest'))):
                    recovery[m & ~opened_root_free(m)].append((m, free, level, selected))
        except (ValueError, KeyError, IndexError) as exc:
            flags.append(f'pieces line {line} {exc}')
    for g, n in LENGTHS.items():
        missing = [j for j in range(1, n+1) if (g, j) not in seen]
        if missing:
            flags.append(f'pieces {g} missing {len(missing)} rows e.g. {missing[0]}')
    for label, hist, sides in [('all', any_count, all_first), ('yes', count, used_first)]:
        gaps = [m for m, v in enumerate(hist) if v == 0]
        extra = sum(v > 1 for v in hist)
        if gaps:
            flags.append(f'{label} pieces missing {len(gaps)} patterns e.g. {names(gaps[0])}')
        if label == 'yes' and extra:
            flags.append(f'yes multiple cover {extra}')
        defects = [c for c in itertools.combinations(S, 3) if sides[frozenset(c)] != 1]
        if defects:
            flags.append(f'{label} first missing/duplicate {len(defects)} e.g. {defects[0]}')
    return flags, hashes, details, recovery, Counter(any_count), Counter(count)


def opened_root_free(m):
    """Drop every hole beyond the fourth in descending order."""
    for _ in range(3):
        m ^= 1 << (m.bit_length()-1)
    return (1 << (m.bit_length()-1)) - 1


# A small mask covers an outside obligation only if all valuations of extra
# splits are covered. Independent bits deliberately admit impossible valuations.
EXTRA = ('4220', '4320', '4330', '3111', '4210', '4310', '4300', 'C>=5', 'A>=7')
TOP = (1 << (1 << len(EXTRA))) - 1
TRUTH = {d: sum(1 << k for k in range(1 << len(EXTRA)) if k & (1 << j))
         for j, d in enumerate(EXTRA)}
require(set(EXTRA[:7]) <= set(T)-set(S), 'extra labels')


@dataclass(frozen=True)
class Row:
    line: int
    pos: int
    m: int
    free: int
    aux: int
    bundle: bool
    digest: str
    fixed_again: tuple


def parse(r, line, hashes):
    g, cut, enc = r['group'], r['cut'], r['encoding']
    require(re.fullmatch(r'0|[1-9][0-9]{0,3}', r['position']), 'position syntax')
    p = int(r['position'])
    require(p < len(POS), 'position range')
    base = POS[p]
    require(g == str(47-base.bit_count()) and r['missing'] == names(base), 'position/labels')
    require(cut in ('all fixed', 'largest', 'smallest'), 'unknown cut')
    free = opened(base, cut)
    require(names(free) == r['open'] and (cut == 'all fixed') == (not free), 'cut/open')
    if g == '43' and not free:
        require(not opened(base, 'largest') or not opened(base, 'smallest'), 'interior all fixed')
    require(enc in ('same formula', 'own encoding', 'subset of its clauses'), 'encoding')
    require(r['author'].strip() and r['checker'] in ('es7.py', 'own C++', 'own C++ and es7.py'), 'source')
    require(r['evidence'] == 'table', 'no table evidence')
    digest = r['sha256']
    require(re.fullmatch('[0-9a-f]{16}([0-9a-f]{48})?', digest) and
            re.fullmatch('[1-9][0-9]*', r['steps']), 'hash/steps')
    bundle = g == '45' and r['author'] == 'Mack Grenfell' and enc == 'own encoding'
    require(not bundle or r['part'] == 'whole', '45 bundle split')
    m, aux, seen, redundant = base, TOP, set(), []
    for token in ([] if r['part'] == 'whole' else r['part'].split(' ')):
        if token in ('C<5', 'C>=5', 'A<7', 'A>=7'):
            d, used = token.replace('<', '>='), '>=' in token
        else:
            require(re.fullmatch(r'[+-][0-9]{4}', token), 'unknown part')
            d, used = token[1:], token[0] == '+'
        require(d not in seen, 'repeated part')
        seen.add(d)
        if d in BIT:
            bit = BIT[d]
            if not free & bit:
                require(bool(m & bit) != used, 'contradicts fixed ' + d)
                redundant.append(d)
            if not used:
                m |= bit
            free &= ~bit
        else:
            require(d in TRUTH, 'unknown extra')
            aux &= TRUTH[d] if used else TOP ^ TRUTH[d]
    if enc == 'same formula':
        require(aux == TOP, 'auxiliary split on same formula')
        match = digest in hashes.get((g, m, free), ())
        # Directly regenerated from the base for a whole piece absent in pieces.tsv.
        if (p, m, free) == (1250, POS[1250], opened(POS[1250], 'largest')):
            match |= digest == '83f3815dc7b013c312545b03641536de5665a7cbfc55c1e6e4a79f7ad4c1e7f9'
        require(match, 'no matching formula with these units')
    return Row(line, p, m, free, aux, bundle, digest, tuple(redundant))


def outside(rows, hashes):
    parsed, issues, by_digest = [], [], defaultdict(set)
    for line, r in enumerate(rows, 2):
        try:
            rec = parse(r, line, hashes)
            parsed.append(rec)
            by_digest[rec.digest].add((rec.m, rec.free, rec.aux))
        except (ValueError, KeyError, IndexError) as exc:
            issues.append((line, str(exc)))
    good = []
    for rec in parsed:
        if len(by_digest[rec.digest]) != 1:
            issues.append((rec.line, 'hash used for inconsistent cases'))
        else:
            good.append(rec)
    block = [a for a in good if a.bundle]
    if block and len({a.m for a in block}) != 153:
        issues.append((0, 'incomplete weight-45 bundle discarded'))
        good = [a for a in good if not a.bundle]
    return good, issues


def coverage(records):
    result = [0]*N
    for rec in records:
        for m in extend(rec.m, rec.free):
            result[m] |= rec.aux
    return result


def holes(values, orientation='largest'):
    missing, partition = {}, bytearray(N)
    for i, base in enumerate(POS):
        for a in extend(base, opened(base, orientation)):
            partition[a] += 1
            if values[a] != TOP:
                missing.setdefault(i, []).append(a)
    require(partition[0] == 0 and partition.count(1) == N-1, 'cut not a partition')
    return missing


def main(out, pieces):
    flags, hashes, *_ = check_pieces(read(pieces, PIECE_FIELDS))
    for f in flags:
        print(f, file=sys.stderr)
    for_rows, issues = outside(read(out, OUT_FIELDS), hashes)
    for line, reason in issues:
        print('excluded outside line', line, reason, file=sys.stderr)
    values = coverage(for_rows)
    missing = holes(values)
    other = holes(values, 'smallest')
    for i, gaps in missing.items():
        print(i, 47-POS[i].bit_count(), names(POS[i]), len(gaps),
              'example', names(min(gaps)))
    print(f'largest_open={len(missing)}/4047',
          f'smallest_open={len(other)}/4047', f'patterns_open={sum(map(len, missing.values()))}/{N-1}',
          f'pieces_issues={len(flags)}', f'outside_exclusions={len(issues)}')
    return 2 if flags else int(bool(missing))


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('python3 second_count.py PATH_TO_outside.tsv PATH_TO_pieces.tsv')
    sys.exit(main(*sys.argv[1:]))
