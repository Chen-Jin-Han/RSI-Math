"""Rules that used to live only in agent instructions, checked instead of restated."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# README「核心目的」：项目创始人原话，不得改写。
CORE_GOALS = [
    '用lean4审核目前人类已有的、能用lean4实现和验证的数学论文，全部用lean4实现并验证一遍；',
    '用lean4尝试构建新的问题，实现一个AI native版本的mathlib证明大全——mathlib2——比现有人类数学家构建的mathlib要大一两个数量级；',
    '当人类尝试定义新的问题的时候，先从mathlib和mathlib2中搜索已有近似证明，尝试拆分成DAG的lemma形式，用mathlib2更加快速便捷地实现部分证明；',
    '最后用大量、超大量的AI Agent尝试大量、巨大量、无限提出新的问题，并且并行in parallel用已有mathlib2去验证或者证伪这些新问题，'
    '最后由数学家 cherry pick出其中有价值的问题和完整证明方案出来。',
]


class AgentRuleTests(unittest.TestCase):
    def test_readme_core_goals_are_verbatim(self):
        text = (ROOT / 'README.md').read_text(encoding='utf-8')
        section = text.split('## 核心目的', 1)[1].split('\n## ', 1)[0]
        items = re.findall(r'^\d+\. (.+)$', section, flags=re.M)
        self.assertEqual(items, CORE_GOALS)

    def test_agents_md_and_claude_md_are_the_same_file(self):
        self.assertEqual((ROOT / 'AGENTS.md').read_bytes(), (ROOT / 'CLAUDE.md').read_bytes())

    def test_paths_named_in_root_instructions_exist(self):
        text = (ROOT / 'CLAUDE.md').read_text(encoding='utf-8')
        spans = re.findall(r'`([^`]+)`|\]\(([^)\s]+)\)', text)
        paths = [p for span in spans for p in re.findall(r'[\w.-]*/[\w./-]*\.\w+', ''.join(span)) if not p.startswith('http')]
        self.assertTrue(paths, 'CLAUDE.md names no repo paths; this test would check nothing')
        for path in paths:
            self.assertTrue((ROOT / path).exists(), f'CLAUDE.md names a path that does not exist: {path}')

    def test_agent_guide_forbidden_list_matches_the_checker(self):
        from forge.leanrun import ALLOWED_AXIOMS
        from forge.statement import FORBIDDEN
        guide = (ROOT / 'forge' / 'AGENT_GUIDE.md').read_text(encoding='utf-8')
        forbidden_line = next(line for line in guide.splitlines() if line.startswith('不允许：'))
        words = set(re.findall(r'`([^`]+)`', forbidden_line))
        self.assertTrue(words and words <= set(FORBIDDEN), words - set(FORBIDDEN))
        axioms_line = next(line for line in guide.splitlines() if line.startswith('允许的公理只有'))
        self.assertEqual(set(re.findall(r'`([^`]+)`', axioms_line)), ALLOWED_AXIOMS)


if __name__ == '__main__':
    unittest.main()
